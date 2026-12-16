module

public import FastEllipticMergedReport
public import MainRoutedSchedule
public import FifthChildSchedule
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-! Astra 6.2. Each actual private screen verifies the two numerical
reports on its current residual before testing the distinct-window quota. -/
noncomputable section
namespace MainPrivateScreenReports
open Finset
open scoped Classical BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Factors := SmallPart.Factors

def cutoff (N : ℕ) (j : Fin 5) : ℕ := 2^MainRoutedSchedule.tagBits N j

def baseCutoff (N : ℕ) (j : Fin 5) : ℕ :=
  min (FifthChildSchedule.algebraicBase N) (cutoff N j)

structure Report (N : ℕ) (j : Fin 5) (remaining : ℕ) where
  base : SmallPart.Tree remaining
  fast : SmallPart.Tree (SmallPart.extract (baseCutoff N j) base).2

def Merged {N : ℕ} {j : Fin 5} {remaining : ℕ} (R : Report N j remaining) :
    SmallPart.Tree remaining :=
  FastEllipticMergedReport.mergeTree (baseCutoff N j) R.base R.fast

def Safe {N : ℕ} {j : Fin 5} {remaining : ℕ} (R : Report N j remaining) : Prop :=
  SmallPart.safe (cutoff N j) R.fast

theorem natPrime {p : ℕ} (h : SmallPart.Prime p) : p.Prime := by
  refine Nat.prime_def.mpr ⟨h.1,?_⟩
  intro d hd
  obtain ⟨k,eq⟩ := hd
  have pn : 0<p := (by decide : 0<2).trans_le h.1
  have kd : k∣p := ⟨d,by simpa only [Nat.mul_comm] using eq⟩
  rcases h.2 d k (eq ▸ dvd_rfl) with pd|pk
  · exact Or.inr (le_antisymm (Nat.le_of_dvd pn ⟨k,eq⟩)
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ⟨k,eq⟩ pn) pd))
  · have kp : k=p := le_antisymm (Nat.le_of_dvd pn kd)
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos kd pn) pk)
    left
    rw [kp,Nat.mul_comm] at eq
    apply Nat.eq_of_mul_eq_mul_left pn
    simpa only [Nat.mul_one] using eq.symm

private theorem smallPrime {p : ℕ} (h : p.Prime) : SmallPart.Prime p :=
  ⟨h.two_le,fun _ _ => h.dvd_mul.mp⟩

theorem value_append (a b : Factors) :
    SmallPart.value (a++b) = SmallPart.value a * SmallPart.value b := by
  induction a with
  | nil => simp [SmallPart.value]
  | cons h t ih => cases h; simp [SmallPart.value,ih,Nat.mul_assoc]

/-- The report retains multiplicities, while the window test counts
distinct prime values from the accumulated verified list. -/
theorem extractPositive {n : ℕ} (y : ℕ) (t : SmallPart.Tree n) : 0<(SmallPart.extract y t).2 := by
  induction t with
  | one => simp [SmallPart.extract]
  | prime p cert =>
    have ppos : 0<p := (by decide : 0<2).trans_le cert.1
    by_cases h : p≤y <;> simp [SmallPart.extract,h,ppos]
  | exhausted a ha => exact (by decide : 0<2).trans_le ha
  | split _ _ _ _ ha hb => exact Nat.mul_pos ha hb
  | power _ _ h => exact Nat.pow_pos h

structure State (argument : ℕ) where
  factors : Factors
  remaining : ℕ
  valid : ∀ pe∈factors,pe.1.Prime ∧ 0<pe.2
  product : SmallPart.value factors * remaining = argument
  remaining_pos : 0<remaining

def initial (argument : ℕ) (positive : 0<argument) : State argument :=
  ⟨[],argument,by simp,by simp [SmallPart.value],positive⟩

def advance {N a : ℕ} {j : Fin 5} (s : State a) (R : Report N j s.remaining) : State a := by
  let result := SmallPart.extract (cutoff N j) (Merged R)
  have h := SmallPart.extractSound (cutoff N j) (Merged R)
  refine ⟨s.factors++result.1,result.2,?_,?_,extractPositive _ (Merged R)⟩
  · intro pe hp
    rcases List.mem_append.mp hp with left|right
    · exact s.valid pe left
    · exact ⟨natPrime (h.1 pe right).1,(h.1 pe right).2.2⟩
  · rw [value_append,Nat.mul_assoc,h.2,s.product]

theorem advance_exact {N a : ℕ} {j : Fin 5} (s : State a) (R : Report N j s.remaining) :
    (advance s R).factors =
      s.factors++(SmallPart.extract (baseCutoff N j) R.base).1++
        (SmallPart.extract (cutoff N j) R.fast).1 := by
  change s.factors++(SmallPart.extract (cutoff N j) (Merged R)).1 = _
  rw [Merged,FastEllipticMergedReport.extraction (base := baseCutoff N j) (y := cutoff N j)
    (min_le_right _ _) R.base R.fast,List.append_assoc]

theorem advance_rough {N a : ℕ} {j : Fin 5} (s : State a) (R : Report N j s.remaining)
    (safe : Safe R) : SmallPart.Rough (cutoff N j) (advance s R).remaining := by
  apply (SmallPart.completeIff _ (Merged R)).mpr
  exact (FastEllipticMergedReport.completeness (min_le_right _ _) R.base R.fast).2 safe

def State.primes {a : ℕ} (s : State a) : Finset ℕ := (s.factors.map Prod.fst).toFinset

def windowPrimes {a : ℕ} (N : ℕ) (j : Fin 5) (s : State a) : Finset ℕ :=
  s.primes.filter (MainRoutedSchedule.Tagged N j)

def passes {a : ℕ} (N : ℕ) (j : Fin 5) (s : State a) : Prop :=
  MainRoutedSchedule.count N j ≤ (windowPrimes N j s).card

def launchable {a : ℕ} (N : ℕ) (s : State a) : Prop :=
  SmallPart.value s.factors = a ∧ ∀ p∈s.primes,∃ j : Fin 5, MainRoutedSchedule.Tagged N j p

theorem factor_support (L : Factors) (ok : ∀ pe∈L,pe.1.Prime ∧ 0<pe.2)
    {p : ℕ} (hp : p.Prime) : p ∈ L.map Prod.fst ↔ p ∣ SmallPart.value L := by
  induction L with
  | nil => simp [SmallPart.value,hp.not_dvd_one]
  | cons x xs ih =>
    have hx := ok x (List.mem_cons_self ..)
    have tail := ih (fun pe h => ok pe (List.mem_cons_of_mem _ h))
    change (p ∈ x.1 :: xs.map Prod.fst) ↔ p ∣ x.1^x.2*SmallPart.value xs
    rw [List.mem_cons,hp.dvd_mul,tail]
    refine or_congr ?_ Iff.rfl
    constructor
    · intro e
      subst p
      exact dvd_pow_self _ hx.2.ne'
    · intro h
      exact (Nat.prime_dvd_prime_iff_eq hp hx.1).mp (hp.dvd_of_dvd_pow h)

theorem State.prime_dvd {a p : ℕ} (s : State a) (hp : p∈s.primes) :
    p.Prime ∧ p∣a := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  have prime := (s.valid v hv).1
  have vd := (factor_support _ s.valid prime).mp (List.mem_map.mpr ⟨v,hv,rfl⟩)
  exact ⟨prime,s.product ▸ vd.trans (dvd_mul_right _ _)⟩

theorem State.find_small {N a p : ℕ} {j : Fin 5} (s : State a)
    (hp : p.Prime) (div : p∣a) (cut : p≤cutoff N j)
    (rough : SmallPart.Rough (cutoff N j) s.remaining) :
    p ∈ s.primes := by
  change p ∈ (s.factors.map Prod.fst).toFinset
  rw [List.mem_toFinset,factor_support _ s.valid hp]
  have d := hp.dvd_mul.mp (s.product.symm ▸ div)
  exact d.resolve_right (rough p (smallPrime hp) cut)

theorem passes_from_primes {N a : ℕ} {j : Fin 5} (s : State a)
    (R : Report N j s.remaining) (safe : Safe R) (P : Finset ℕ)
    (amount : MainRoutedSchedule.count N j≤P.card)
    (clean : ∀ p∈P,MainRoutedSchedule.Tagged N j p ∧ p∣a ∧ p≤cutoff N j) :
    passes N j (advance s R) := by
  apply amount.trans (card_le_card _)
  intro p hp
  have h := clean p hp
  exact mem_filter.mpr ⟨(advance s R).find_small h.1.1 h.2.1 h.2.2 (advance_rough s R safe),h.1⟩

theorem launch_from_primes {N a : ℕ} {j : Fin 5} (s : State a)
    (R : Report N j s.remaining) (safe : Safe R)
    (clean : ∀ p : ℕ,p.Prime → p∣a → p≤cutoff N j ∧
      ∃ i : Fin 5,MainRoutedSchedule.Tagged N i p) :
    launchable N (advance s R) := by
  let t := advance s R
  have remainDvd : t.remaining∣a := ⟨SmallPart.value t.factors,by
    rw [Nat.mul_comm]
    exact t.product.symm⟩
  have one : t.remaining=1 := by
    by_contra h
    let p := t.remaining.minFac
    have pp : p.Prime := Nat.minFac_prime h
    have pd : p∣t.remaining := Nat.minFac_dvd _
    have allowed := clean p pp (pd.trans remainDvd)
    exact advance_rough s R safe p (smallPrime pp) allowed.1 pd
  refine ⟨?_,?_⟩
  · change SmallPart.value t.factors=a
    simpa only [one,mul_one] using t.product
  · intro p hp
    obtain ⟨prime,dvd⟩ := t.prime_dvd hp
    exact (clean p prime dvd).2

end MainPrivateScreenReports
