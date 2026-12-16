module

public import SmallFactorPreparation
public import MainInternalFreshTape

@[expose] public section

/-! Astra 6.2. Deterministic and random branches return the same verified
factor tree. Fresh bits at distinct visited frames are separate coordinates. -/
noncomputable section
namespace SmallFactorDispatcher
open Filter Finset SmallFactorBranch SmallFactorPreparation
open GuardedCantorArithmetic GuardedCantorRecognition
open scoped Classical BigOperators Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

inductive Outcome (a : ℕ) where
  | one (eqn : a=1)
  | prime (cert : a.Prime)
  | divide (d : Divisor a)
  | compress (w : Power a)
  | exhausted (cert : 2≤a)

def next (a y L : ℕ) (pos : 0<a) (bits : Blocks a y L) : Outcome a :=
  match prepare a (cutoff y) pos with
  | .one h => .one h
  | .prime h => .prime h
  | .divide d => .divide d
  | .compress w => .compress w
  | .curves h _ =>
    letI : NeZero a := ⟨by omega⟩
    letI : Fact (1<a) := ⟨h⟩
    match split a y L bits with
    | some d => .divide d
    | none => .exhausted h

def badStop (y : ℕ) {a : ℕ} : Outcome a → Prop
  | .exhausted _ => ¬SmallPart.Rough y a
  | _ => False

theorem checkedPrime {p : ℕ} (hp : p.Prime) : SmallPart.Prime p :=
  ⟨hp.two_le,fun _ _ => hp.dvd_mul.mp⟩

theorem ordinaryPrime {p : ℕ} (hp : SmallPart.Prime p) : p.Prime := by
  have pp := Nat.minFac_prime (show p≠1 by have := hp.1; omega)
  have e := SmallPart.primeDivisor hp (checkedPrime pp) (Nat.minFac_dvd p)
  simpa only [e] using pp

theorem returnedDyadic (rh : RiemannHypothesis) (lpp : PublishedFibres) :
    ∀ᶠ y : ℕ in atTop, ∀ (a L : ℕ) (pos : 0<a),
      2^(128*L)*((univ : Finset (Blocks a y L)).filter
        (fun b => badStop y (next a y L pos b))).card ≤ Fintype.card (Blocks a y L) := by
  classical
  filter_upwards [branchAmplification rh lpp] with y price
  intro a L pos
  cases step : prepare a (cutoff y) pos with
  | one h => simp [next,step,badStop]
  | prime h => simp [next,step,badStop]
  | divide d => simp [next,step,badStop]
  | compress w => simp [next,step,badStop]
  | curves gt comp =>
    letI : NeZero a := ⟨by omega⟩
    letI : Fact (1<a) := ⟨gt⟩
    by_cases rough : SmallPart.Rough y a
    · have empty : ∀ b : Blocks a y L,¬badStop y (next a y L pos b) := by
        intro b
        simp only [next,step]
        cases split a y L b <;> simp [badStop,rough]
      simp [empty]
    · unfold SmallPart.Rough at rough
      push_neg at rough
      obtain ⟨p,pr,py,pa⟩ := rough
      have pp := ordinaryPrime pr
      obtain ⟨large,notpower⟩ := curveInputs step pp pa
      have another : ∃q : ℕ,q.Prime ∧ p*q∣a ∧ p.Coprime q := by
        by_contra! no
        have all : ∀{q : ℕ},q.Prime → q∣a → q=p := by
          intro q qp qa
          by_contra ne
          have cp := (Nat.coprime_primes pp qp).mpr (Ne.symm ne)
          exact no q qp (cp.mul_dvd_of_dvd_of_dvd pa qa) cp
        have pw := Nat.eq_prime_pow_of_unique_prime_dvd pos.ne' all
        by_cases big : 2≤a.primeFactorsList.length
        · exact notpower _ big pw
        · have cases' : a.primeFactorsList.length=0 ∨ a.primeFactorsList.length=1 := by omega
          rcases cases' with k|k
          · rw [k,pow_zero] at pw
            omega
          · rw [k,pow_one] at pw
            exact comp (pw ▸ pp)
      obtain ⟨q,qp,qa,cop⟩ := another
      letI : NeZero p := ⟨pp.ne_zero⟩
      letI : Fact p.Prime := ⟨pp⟩
      letI : Fact (1<p) := ⟨pp.one_lt⟩
      letI : NeZero q := ⟨qp.ne_zero⟩
      letI : Fact q.Prime := ⟨qp⟩
      letI : Fact (1<q) := ⟨qp.one_lt⟩
      have price' := price p a q L large py qa cop
      rw [←failedCount,←blockCard] at price'
      have eq : (univ.filter (fun b : Blocks a y L => badStop y (next a y L pos b)))=
          univ.filter (fun b => split a y L b=none) := by
        ext b
        simp only [mem_filter,mem_univ,true_and,next,step]
        cases split a y L b <;> simp [badStop]
        exact fun safe => safe p pr py pa
      rw [eq]
      simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using price'

abbrev Local (B y L : ℕ) := (i : Fin (B+1)) → Blocks i.val y L

def Coins (B y L : ℕ) : ℕ → Type
  | 0 => PUnit
  | h+1 => Local B y L × (Coins B y L h × Coins B y L h)

instance coinsFintype (B y L : ℕ) : (h : ℕ) → Fintype (Coins B y L h)
  | 0 => inferInstanceAs (Fintype PUnit)
  | h+1 =>
    letI := coinsFintype B y L h
    inferInstanceAs (Fintype (Local B y L × (Coins B y L h × Coins B y L h)))

instance coinsNonempty (B y L : ℕ) : (h : ℕ) → Nonempty (Coins B y L h)
  | 0 => ⟨PUnit.unit⟩
  | h+1 =>
    letI := coinsNonempty B y L h
    inferInstanceAs (Nonempty (Local B y L × (Coins B y L h × Coins B y L h)))

theorem divideFacts {a : ℕ} (d : Divisor a) :
    2≤a/d.val ∧ a/d.val<a ∧ d.val*(a/d.val)=a := by
  have ⟨lo,hi,dvd⟩ := d.property
  have eq := Nat.mul_div_cancel' dvd
  have an : 0<a := by omega
  have lower : 2≤a/d.val := by
    generalize ident : a/d.val=b at eq ⊢
    cases b with
    | zero => simp at eq; omega
    | succ b => cases b with
      | zero => simp at eq; omega
      | succ b => omega
  exact ⟨lower,Nat.div_lt_self an lo,eq⟩

def joined {a : ℕ} (d : Divisor a) (x : SmallPart.Tree d.val)
    (y : SmallPart.Tree (a/d.val)) : SmallPart.Tree a :=
  (divideFacts d).2.2 ▸ SmallPart.Tree.split d.property.1 (divideFacts d).1 x y

def powered {a : ℕ} (w : Power a) (x : SmallPart.Tree w.base) : SmallPart.Tree a :=
  let eq : w.base^(w.exponent-1+1)=a := by
    rw [Nat.sub_add_cancel (by have := w.exponent_ge; omega),w.eqn]
  eq ▸ SmallPart.Tree.power x (w.exponent-1)

theorem safeCast {a b y : ℕ} (e : a=b) (t : SmallPart.Tree a) :
    SmallPart.safe y (e ▸ t) = SmallPart.safe y t := by subst b; rfl

theorem joinedSafe {a y : ℕ} (d : Divisor a) (x : SmallPart.Tree d.val)
    (z : SmallPart.Tree (a/d.val)) :
    SmallPart.safe y (joined d x z) ↔ SmallPart.safe y x ∧ SmallPart.safe y z := by
  unfold joined
  rw [safeCast]
  rfl

theorem poweredSafe {a y : ℕ} (w : Power a) (x : SmallPart.Tree w.base) :
    SmallPart.safe y (powered w x) ↔ SmallPart.safe y x := by
  unfold powered
  rw [safeCast]
  rfl

def leaf (a : ℕ) (pos : 0<a) : SmallPart.Tree a :=
  if e : a=1 then e ▸ SmallPart.Tree.one else .exhausted a (by omega)

def run (B y L : ℕ) : (h : ℕ) → (a : ℕ) → 0<a → a≤B → Coins B y L h → SmallPart.Tree a
  | 0,a,p,_,_ => leaf a p
  | h+1,a,p,le,(b,left,right) =>
    match next a y L p (b ⟨a,Nat.lt_succ_of_le le⟩) with
    | .one eq => eq ▸ SmallPart.Tree.one
    | .prime hp => .prime a (checkedPrime hp)
    | .exhausted ha => .exhausted a ha
    | .divide d =>
      let f := divideFacts d
      joined d (run B y L h d.val (by have := d.property.1; omega) (d.property.2.1.le.trans le) left)
        (run B y L h (a/d.val) (by omega) (f.2.1.le.trans le) right)
    | .compress w =>
      powered w (run B y L h w.base (by have := w.base_ge; omega) (w.base_lt.le.trans le) left)

end SmallFactorDispatcher
#print axioms SmallFactorDispatcher.returnedDyadic
