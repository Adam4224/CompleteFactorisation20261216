module

public import BitCantorDenseStep
public import GuardedCantorSpecialize

@[expose] public section

/-! Every successful guarded addition returns compact coefficients with
the same degree bounds as the polynomial reference. This prevents list
growth before a subsequent failed or successful addition. -/
namespace BitCantorDenseWidth

open Polynomial GuardedCantorArithmetic BitCantorDenseStep
open BitCantorDenseDegree (leading degree degree_eq trim)
open BitCantorDenseCoefficients (poly)
open BitCantorDenseSetup (mapResult)
open scoped Polynomial

set_option maxHeartbeats 1600000

theorem trim_idem {R : Type*} [CommRing R] [DecidableEq R] (p : List R) : trim (trim p) = trim p := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    rw [trim]
    cases h : trim q with
    | nil =>
      by_cases zero : a = 0 <;> simp [h,zero,trim]
    | cons b bs =>
      rw [h] at ih
      change trim (a :: b :: bs) = a :: b :: bs
      rw [trim,ih]

theorem trim_length {R : Type*} [CommRing R] [DecidableEq R] (p : List R) :
    (trim p).length = match leading p with | none => 0 | some (i,_) => i+1 := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    cases h : leading q with
    | none =>
      have th : trim q = [] := List.length_eq_zero_iff.mp (by simpa only [h] using ih)
      by_cases zero : a = 0 <;> simp [leading,trim,h,th,zero]
    | some ix =>
      obtain ⟨i,x⟩ := ix
      have length : (trim q).length=i+1 := by simpa only [h] using ih
      cases tail : trim q with
      | nil => simp [tail] at length
      | cons b bs =>
        rw [tail] at length
        simp only [trim,leading,h,tail,List.length_cons,length]

theorem length_bound {R : Type*} [CommRing R] [DecidableEq R] (p : List R) (small : trim p = p) :
    p.length ≤ (poly p).natDegree+1 := by
  have compact : (trim p).length ≤ BitCantorDenseDegree.degree p+1 := by
    rw [trim_length]
    cases h : leading p with
    | none => exact Nat.zero_le _
    | some ix =>
      obtain ⟨i,a⟩ := ix
      simp only [BitCantorDenseDegree.degree,h]
      exact Nat.le_refl _
  rwa [small,degree_eq] at compact

variable {n : ℕ} [NeZero n] [Fact (1<n)]

def Compact (a : Pair n) : Prop := trim a.u=a.u ∧ trim a.v=a.v

private theorem normalize_ok {f : List (ZMod n)} {q : List (ZMod n) × ZMod n}
    (h : BitCantorDenseEuclid.normalize f = .ok q) : trim q.1 = q.1 := by
  unfold BitCantorDenseEuclid.normalize at h
  dsimp only at h
  split at h
  · cases h
    rfl
  · cases h
    apply trim_idem
  · contradiction

private theorem compose_ok {f : List (ZMod n)} {a b c : Pair n} (h : compose f a b = .ok c) : Compact c := by
  unfold compose at h
  obtain ⟨w,_,h⟩ := GuardedCantorSpecialize.bindOk h
  obtain ⟨x,_,h⟩ := GuardedCantorSpecialize.bindOk h
  obtain ⟨y,_,h⟩ := GuardedCantorSpecialize.bindOk h
  obtain ⟨q,_,h⟩ := GuardedCantorSpecialize.bindOk h
  cases h
  exact ⟨trim_idem _,trim_idem _⟩

private theorem reduce_ok {f : List (ZMod n)} {a b : Pair n} (compact : Compact a) (h : reduce f a = .ok b) : Compact b := by
  unfold reduce at h
  split at h
  · cases h
    exact compact
  · obtain ⟨q,_,h⟩ := GuardedCantorSpecialize.bindOk h
    obtain ⟨z,hz,h⟩ := GuardedCantorSpecialize.bindOk h
    cases h
    exact ⟨normalize_ok hz,trim_idem _⟩

theorem add_compact {f : List (ZMod n)} {a b c : Pair n} (h : addPoint f a b = .ok c) : Compact c := by
  obtain ⟨v,hv,hc⟩ := GuardedCantorSpecialize.bindOk h
  exact reduce_ok (compose_ok hv) hc

theorem reduced_width {a : Pair n} (compact : Compact a) (r : (pairImage a).reduced) :
    a.u.length≤3 ∧ a.v.length≤3 := by
  obtain ⟨hu,hv⟩ := r
  have ul := length_bound a.u compact.1
  have vl := length_bound a.v compact.2
  change (poly a.u).natDegree ≤ 2 at hu
  change (poly a.v).degree < (poly a.u).degree at hv
  have vd : (poly a.v).natDegree ≤ 2 := by
    by_cases vz : poly a.v = 0
    · simp [vz]
    · exact (Polynomial.natDegree_lt_natDegree vz hv).le.trans hu
  exact ⟨by omega,by omega⟩

theorem add_output_width {p : ℕ} [Fact p.Prime] [NeZero p] [Fact (1<p)] (hp : p∣n)
    (f : List (ZMod n)) (monic : (poly f).Monic) (curve : (poly f).natDegree=5) {a b c : Pair n}
    (ha : GuardedCantorScalar.GoodAt hp (poly f) (pairImage a))
    (hb : GuardedCantorScalar.GoodAt hp (poly f) (pairImage b)) (e : addPoint f a b = .ok c) :
    c.u.length≤3 ∧ c.v.length≤3 := by
  have correspondence : GuardedCantorStep.add (poly f) (pairImage a) (pairImage b) = .ok (pairImage c) := by
    simpa only [e,mapResult] using (add_eq_reference f a b).symm
  have tracked := GuardedCantorSpecialize.addTracking hp monic curve ha hb
  rw [correspondence] at tracked
  exact reduced_width (add_compact e) tracked.reduced

end BitCantorDenseWidth

set_option linter.hashCommand false in
#print axioms BitCantorDenseWidth.add_output_width
