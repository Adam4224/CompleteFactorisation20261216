module

public import Lean

@[expose] public section

/-! Astra 6.2. Finite correctness and amplification for KeyBreak II E.1--E.3.
The factor-tree constructors carry verified arithmetic facts. They do not provide
the procedure that generates the proper splits, nor its single-trial density. -/
namespace SmallPart



/-- Prime in the multiplicative sense over the natural numbers. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b, p ∣ a*b → p ∣ a ∨ p ∣ b

theorem primeDivisor {p q : Nat} (hp : Prime p) (hq : Prime q) (h : q ∣ p) :
    q = p := by
  obtain ⟨k, eq⟩ := h
  have hdiv : q ∣ p := ⟨k,eq⟩
  have split := hp.2 q k (eq ▸ Nat.dvd_refl (q*k))
  have hpos : 0 < k := by
    cases k with
    | zero => simp at eq; have := hp.1; omega
    | succ k => omega
  rcases split with d | d
  · exact Nat.le_antisymm (Nat.le_of_dvd (by have := hp.1; omega) hdiv)
      (Nat.le_of_dvd (by have := hq.1; omega) d)
  · have hle := Nat.le_of_dvd hpos d
    have big := Nat.mul_le_mul_right k hq.1
    omega

def Rough (y r : Nat) := ∀ p, Prime p → p ≤ y → ¬ p ∣ r

theorem roughOne (y : Nat) : Rough y 1 := by
  intro p hp _ d
  have := Nat.le_of_dvd (by decide : 0 < 1) d
  have := hp.1
  omega

theorem roughMul {y a b : Nat} (ha : Rough y a) (hb : Rough y b) : Rough y (a*b) := by
  intro p hp hy d
  exact (hp.2 _ _ d).elim (ha _ hp hy) (hb _ hp hy)

theorem roughPow {y a : Nat} (h : Rough y a) (e : Nat) : Rough y (a^e) := by
  induction e with
  | zero => exact roughOne y
  | succ e ih => rw [Nat.pow_succ]; exact roughMul ih h

/-- A bounded splitting run may leave composite branches unresolved. A power
node stores the multiplicity once, even when later splits of its base fail. -/
inductive Tree : Nat → Type where
  | one : Tree 1
  | prime (p : Nat) (cert : Prime p) : Tree p
  | exhausted (a : Nat) (ha : 2 ≤ a) : Tree a
  | split {a b} (ha : 2 ≤ a) (hb : 2 ≤ b) (l : Tree a) (r : Tree b) : Tree (a*b)
  | power {a} (t : Tree a) (k : Nat) : Tree (a^(k+1))

abbrev Factors := List (Nat × Nat)

def value : Factors → Nat
  | [] => 1
  | (p,e)::tail => p^e * value tail

def raise (e : Nat) (f : Factors) : Factors := f.map fun pe => (pe.1, pe.2*e)

private theorem valueAppend (a b : Factors) : value (a++b) = value a * value b := by
  induction a with
  | nil => simp [value]
  | cons h t ih => cases h; simp [value, ih, Nat.mul_assoc]

private theorem valueRaise (e : Nat) (f : Factors) : value (raise e f) = (value f)^e := by
  induction f with
  | nil => simp [raise, value]
  | cons pe tail ih =>
    rcases pe with ⟨p,k⟩
    change p^(k*e) * value (raise e tail) = (p^k * value tail)^e
    rw [ih, Nat.pow_mul, Nat.mul_pow]

/-- Reading the output is executable on a recorded run. -/
def extract (y : Nat) : {n : Nat} → Tree n → Factors × Nat
  | _, .one => ([],1)
  | _, .prime p _ => if p ≤ y then ([(p,1)],1) else ([],p)
  | _, .exhausted a _ => ([],a)
  | _, .split _ _ l r =>
    let a := extract y l
    let b := extract y r
    (a.1 ++ b.1, a.2*b.2)
  | _, .power t k =>
    let a := extract y t
    (raise (k+1) a.1, a.2^(k+1))

def verified (y : Nat) (f : Factors) := ∀ pe ∈ f, Prime pe.1 ∧ pe.1 ≤ y ∧ 0 < pe.2

private theorem appendCases {α} {a : α} (xs ys : List α) (h : a ∈ xs ++ ys) :
    a ∈ xs ∨ a ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with eq | tail
    · exact Or.inl (List.mem_cons.mpr (Or.inl eq))
    · exact (ih tail).imp (fun hm => List.mem_cons.mpr (Or.inr hm)) id

theorem extractSound {n} (y : Nat) (t : Tree n) :
    verified y (extract y t).1 ∧ value (extract y t).1 * (extract y t).2 = n := by
  induction t with
  | one => simp [verified, extract, value]
  | prime p hp =>
    by_cases h : p ≤ y <;> simp [verified, extract, h, value, hp]
  | exhausted a _ => simp [verified, extract, value]
  | split _ _ l r hl hr =>
    constructor
    · intro pe hm
      rcases appendCases _ _ hm with hm | hm
      · exact hl.1 pe hm
      · exact hr.1 pe hm
    · simp only [extract, valueAppend]
      calc
        _ = (value (extract y l).1 * (extract y l).2) *
            (value (extract y r).1 * (extract y r).2) := by ac_rfl
        _ = _ := by rw [hl.2, hr.2]
  | power t k ih =>
    constructor
    · intro pe hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hp, hy, he⟩ := ih.1 x hx
      exact ⟨hp,hy,Nat.mul_pos he (by omega)⟩
    · simp only [extract, valueRaise, ← Nat.mul_pow, ih.2]

/-- Exhaustion matters precisely when that branch retains a requested prime. -/
def safe (y : Nat) : {n : Nat} → Tree n → Prop
  | _, .exhausted a _ => Rough y a
  | _, .split _ _ l r => safe y l ∧ safe y r
  | _, .power t _ => safe y t
  | _, .one => True
  | _, .prime _ _ => True

theorem completeIff {n} (y : Nat) (t : Tree n) :
    Rough y (extract y t).2 ↔ safe y t := by
  induction t with
  | one => exact ⟨fun _ => trivial, fun _ => roughOne y⟩
  | prime p hp =>
    simp only [safe, iff_true]
    by_cases h : p ≤ y
    · simpa [extract, h] using roughOne y
    · simp only [extract, if_neg h]
      intro q hq hy d
      exact h ((primeDivisor hp hq d) ▸ hy)
  | exhausted a _ => exact Iff.rfl
  | split _ _ l r hl hr =>
    change Rough y (_ * _) ↔ safe y l ∧ safe y r
    constructor
    · intro h
      exact ⟨hl.mp (fun p hp hy d => h p hp hy (Nat.dvd_trans d (Nat.dvd_mul_right _ _))),
             hr.mp (fun p hp hy d => h p hp hy (Nat.dvd_trans d (Nat.dvd_mul_left _ _)))⟩
    · intro ⟨a,b⟩
      exact roughMul (hl.mpr a) (hr.mpr b)
  | power t k ih =>
    constructor
    · intro h
      apply ih.mp
      intro p hp hy d
      apply h p hp hy
      change p ∣ (extract y t).2^(k+1)
      rw [Nat.pow_succ]
      exact Nat.dvd_trans d (Nat.dvd_mul_left _ _)
    · intro h
      exact roughPow (ih.mpr h) _

/-- The mass of remaining failing tapes for independent repetitions is the
product of their counts. For D equiprobability units and failure probability
at most (D-1)/D, one block of D repetitions already halves the failure mass. -/
theorem blockHalves (d : Nat) : 2 * d^(d+1) ≤ (d+1)^(d+1) := by
  have bern (k : Nat) : d^(k+1) + (k+1)*d^k ≤ (d+1)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := Nat.mul_le_mul_right (d+1) ih
      rw [Nat.pow_succ (d+1) (k+1)]
      apply Nat.le_trans _ h
      have heq : ((k+1)*d^k)*d = (k+1)*d^(k+1) := by rw [Nat.pow_succ, Nat.mul_assoc]
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul (d^(k+1)), heq, ← Nat.pow_succ]
      rw [Nat.succ_mul (k+1)]
      have same : d ^ (k+1+1) = d ^ (k+1).succ := rfl
      have pos := Nat.zero_le ((k+1)*d^k)
      omega
  have eq : (d+1)*d^d = d^(d+1)+d^d := by rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ]; ac_rfl
  have h := bern d
  rw [eq] at h
  omega

def ceilDiv (a d : Nat) := (a+d-1)/d
def lossDen (k : Nat) := 2^(ceilDiv (2001*k) 2000)
def trials (k L : Nat) := 2^(ceilDiv (1001*k) 1000)*L

theorem enoughTrials (k L : Nat) (large : 16000 ≤ k) :
    lossDen k * (128*L) ≤ trials k L := by
  have gap : ceilDiv (2001*k) 2000 + 7 ≤ ceilDiv (1001*k) 1000 := by
    unfold ceilDiv
    omega
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) gap
  rw [Nat.pow_add] at pow
  unfold lossDen trials
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right L pow

/-- Number of scalar stages times repetitions, before polynomial bit costs. -/
theorem stageBudget (k L : Nat) : 2^k * trials k L = 2^(ceilDiv (2001*k) 1000)*L := by
  unfold trials
  rw [← Nat.mul_assoc, ← Nat.pow_add]
  have eq : k + ceilDiv (1001*k) 1000 = ceilDiv (2001*k) 1000 := by
    unfold ceilDiv
    omega
  rw [eq]

/-- Number of terminal factors before accounting for compressed multiplicities. -/
def leaves : {n : Nat} → Tree n → Nat
  | _, .one => 0
  | _, .prime _ _ => 1
  | _, .exhausted _ _ => 1
  | _, .split _ _ l r => leaves l + leaves r
  | _, .power t _ => leaves t

def calls : {n : Nat} → Tree n → Nat
  | _, .one => 0
  | _, .prime _ _ => 0
  | _, .exhausted _ _ => 1
  | _, .split _ _ l r => 1 + calls l + calls r
  | _, .power t _ => calls t

private theorem leavesPos {n} (t : Tree n) : 2 ≤ n → 0 < leaves t := by
  induction t with
  | one => omega
  | prime => intro; exact Nat.zero_lt_succ 0
  | exhausted => intro; exact Nat.zero_lt_succ 0
  | split ha _ l r hl _ =>
    intro
    change 0 < leaves l + leaves r
    have := hl ha
    omega
  | @power a _t k ih =>
    intro h
    apply ih
    by_cases hz : a = 0
    · simp [hz, Nat.pow_succ] at h
    · by_cases h1 : a = 1
      · simp [h1] at h
      · omega

theorem treeSize {n} (t : Tree n) :
    2^(leaves t) ≤ n ∧ calls t ≤ 2*leaves t - 1 := by
  induction t with
  | one => decide
  | prime p h => exact ⟨h.1,by simp [calls,leaves]⟩
  | exhausted a ha => exact ⟨ha,by simp [calls,leaves]⟩
  | split ha hb l r hl hr =>
    have pl := leavesPos l ha
    have pr := leavesPos r hb
    simp only [leaves, calls, Nat.pow_add]
    exact ⟨Nat.mul_le_mul hl.1 hr.1,by omega⟩
  | power t k ih =>
    refine ⟨Nat.le_trans ih.1 ?_, ih.2⟩
    rename_i a
    have pos : 0 < a := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) ih.1
    have powpos : 1 ≤ a^k := Nat.pow_pos pos
    simpa only [Nat.one_mul, Nat.pow_succ] using Nat.mul_le_mul_right a powpos

private theorem samePowLE {a b : Nat} (h : a ≤ b) (k : Nat) : a^k ≤ b^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => simpa only [Nat.pow_succ] using Nat.mul_le_mul ih h

/-- bad/total is the failure mass of one uniform finite trial. The left side
counts all-failure tapes after independent repetitions, clearing denominators.
The hypothesis is the single-trial supply obligation at this cutoff. -/
theorem amplification {bad total k L : Nat} (large : 16000 ≤ k) (hb : bad ≤ total)
    (supply : lossDen k * bad ≤ (lossDen k - 1)*total) :
    2^(128*L) * bad^(trials k L) ≤ total^(trials k L) := by
  let D := lossDen k
  have hd : 0 < D := Nat.pow_pos (by decide : 0 < 2)
  have block : 2 * bad^D ≤ total^D := by
    have b := blockHalves (D-1)
    have eq : D-1+1 = D := by omega
    rw [eq] at b
    have bounds := samePowLE supply D
    simp only [Nat.mul_pow] at bounds
    apply Nat.le_of_mul_le_mul_left (c := D^D) _ (Nat.pow_pos hd)
    calc
      D^D * (2*bad^D) = 2*(D^D*bad^D) := Nat.mul_left_comm _ _ _
      _ ≤ 2*((D-1)^D*total^D) := Nat.mul_le_mul_left 2 bounds
      _ = (2*(D-1)^D)*total^D := (Nat.mul_assoc _ _ _).symm
      _ ≤ D^D*total^D := Nat.mul_le_mul_right _ b
  let blocks := 128*L
  have h := samePowLE block blocks
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  have fits : D*blocks ≤ trials k L := enoughTrials k L large
  obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le fits
  rw [eq, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul h (samePowLE hb extra)

attribute [local instance] Classical.propDecidable

/-- Number of positive integers at most n satisfying a predicate. -/
noncomputable def tally (P : Nat → Prop) : Nat → Nat := by
  exact fun n => Nat.rec 0 (fun k acc => acc + (if P (k+1) then 1 else 0)) n

private theorem tallyStep (P : Nat → Prop) [DecidablePred P] (n : Nat) :
    tally P (n+1) = tally P n + (if P (n+1) then 1 else 0) := by
  by_cases h : P (n+1) <;> simp [tally,h]

private theorem tallyMono (P : Nat → Prop) {a b : Nat} (h : a ≤ b) :
    tally P a ≤ tally P b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [Nat.add_succ, tallyStep]; omega

def evenLift (P : Nat → Prop) (m : Nat) := m % 2 = 0 ∧ P (m/2)

private theorem tallyDouble (P : Nat → Prop) (n : Nat) :
    tally (evenLift P) n = tally P (n/2) := by
  have even (k : Nat) : tally (evenLift P) (2*k) = tally P k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega, tallyStep, tallyStep, ih, tallyStep P]
      have no : ¬ evenLift P (2*k+1) := by intro h; have := h.1; omega
      have yes : evenLift P (2*k+1+1) ↔ P (k+1) := by
        unfold evenLift
        rw [show (2*k+1+1)/2 = k+1 by omega]
        exact ⟨And.right,fun h => ⟨by omega,h⟩⟩
      simp [no,yes]
  by_cases h : n%2 = 0
  · calc
      _ = tally (evenLift P) (2*(n/2)) := congrArg _ (by omega)
      _ = _ := even _
  · have hn : n = 2*(n/2)+1 := by omega
    have no : ¬ evenLift P (2*(n/2)+1) := by intro ha; have := ha.1; omega
    calc
      _ = tally (evenLift P) (2*(n/2)+1) := congrArg _ hn
      _ = _ := by rw [tallyStep, even]; simp [no]

def Smooth (y n : Nat) := 0 < n ∧ ∀ p, Prime p → p ∣ n → p ≤ y

private theorem smoothDouble {y : Nat} (hy : 2 ≤ y) (m : Nat) :
    Smooth y (2*m) ↔ Smooth y m := by
  constructor
  · intro h
    exact ⟨by have := h.1; omega,
      fun p hp d => h.2 p hp (Nat.dvd_trans d (Nat.dvd_mul_left _ _))⟩
  · intro h
    refine ⟨by have := h.1; omega, ?_⟩
    intro p hp d
    rcases hp.2 _ _ d with two | small
    · exact Nat.le_trans (Nat.le_of_dvd (by decide) two) hy
    · exact h.2 _ hp small

noncomputable def interval (P : Nat → Prop) (lo hi : Nat) := tally P hi - tally P lo

/-- The actual smooth integers of 2-adic valuation one in (lo,hi].
The two counts on the right and left are ordinary smooth-number counts
at the halved and quartered endpoints, with all floors retained. -/
theorem valuationOneCount {y lo hi : Nat} (hy : 2 ≤ y) (ord : lo ≤ hi) :
    interval (fun n => Smooth y n ∧ n%4=2) lo hi +
      interval (Smooth y) (lo/4) (hi/4) = interval (Smooth y) (lo/2) (hi/2) := by
  let S := Smooth y
  let A := fun n => S n ∧ n%4=2
  let B := evenLift (evenLift S)
  let E := evenLift S
  have part (n : Nat) : (if A n then 1 else 0 : Nat) + (if B n then 1 else 0) =
      (if E n then 1 else 0) := by
    by_cases hn : n%2=0
    · have heq : n = 2*(n/2) := by omega
      have s1 : S n ↔ S (n/2) := (congrArg S heq).to_iff.trans (smoothDouble hy _)
      by_cases hn4 : n%4=0
      · have half : n/2 = 2*((n/2)/2) := by omega
        have s2 : S (n/2) ↔ S ((n/2)/2) := (congrArg S half).to_iff.trans (smoothDouble hy _)
        have nh : n%4 ≠ 2 := by omega
        have hh : (n/2)%2=0 := by omega
        simp [A,B,E,evenLift,hn,nh,hh,s2]
      · have hh : (n/2)%2≠0 := by omega
        have two : n%4=2 := by omega
        simp [A,B,E,evenLift,hn,two,hh,s1]
    · have hn4 : n%4≠2 := by omega
      simp [A,B,E,evenLift,hn,hn4]
  have prefixCount (n : Nat) : tally A n + tally B n = tally E n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tallyStep, tallyStep B, tallyStep E]; have := part (n+1); omega
  have counts (n : Nat) : tally A n + tally S (n/4) = tally S (n/2) := by
    have h := prefixCount n
    change tally A n + tally (evenLift (evenLift S)) n = tally (evenLift S) n at h
    simp only [tallyDouble] at h
    simpa [show n/2/2 = n/4 by omega] using h
  have low := counts lo
  have high := counts hi
  have am := tallyMono A ord
  have bm := tallyMono S (show lo/4 ≤ hi/4 by omega)
  change tally A hi - tally A lo + (tally S (hi/4) - tally S (lo/4)) =
    tally S (hi/2) - tally S (lo/2)
  omega

#print axioms valuationOneCount
#print axioms treeSize
#print axioms amplification
#print axioms extractSound
#print axioms completeIff
#print axioms blockHalves
#print axioms enoughTrials
#print axioms stageBudget
end SmallPart
