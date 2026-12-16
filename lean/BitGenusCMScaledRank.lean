module

public import BitGenusCMBalancedPull
public import BitGenusCMCurveGrowth

@[expose] public section

/-! Degree bounds apply when each coordinate system is represented with
a common multiplier which can be chosen separately at each sample. -/
noncomputable section
namespace BitGenusCM.Periods
open Module Normalized
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
variable {M P : Type} [AddCommGroup M] [AddCommGroup P]
variable {L : Periods M} {S : Periods P} {O : ValuationSubring ℂ} {m n d : ℕ}
open Projective
variable {I X : Type} {N : L.Normalized O} (T : N.Frame)
variable {W : Q L → I → κ O}

include T

theorem grade_scaled {c f : Q L → κ O}
    (g : ∀ i, L.Grade O (4*m) (fun x => c x * W x i)) (r : Rep W d f) :
    L.Grade O (4*m*d) (fun x => c x ^ d * f x) := by
  obtain ⟨P,h,e⟩ := r
  rw [funext e]
  clear e
  induction h with
  | zero k =>
    simp only [mul_zero];exact Grade.zero L O (((by decide : Even 4).mul_right m).mul_right k)
  | const a =>
    have u := ((N.coord_grade T 0).pow 0).smul a
    simpa only [pow_zero,Pi.one_def,Pi.smul_def,smul_eq_mul,mul_one,one_mul,mul_zero] using u
  | add _ _ u v =>
    have h := u.sub (v.smul (-1))
    simpa only [neg_one_smul,sub_neg_eq_add,Pi.add_def,mul_add] using h
  | @step k f i _ u =>
    rw [Nat.mul_succ]
    simpa only [Pi.mul_def,pow_succ,mul_mul_mul_comm (c _ ^ _) (c _)] using u.mul (g i)

theorem grade_capacity (pos : 0 < d) (r : ∀ x, ∃ c : Q L → κ O, c x ≠ 0 ∧
    ∀ i, L.Grade O (4*m) (fun y => c y * W y i)) (pm : 0 < m) :
    Capacity W d (256*(m*d)^2) := by
  have h : ∃ k : ℕ, m*d ≤ (2^k)^2 := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (m*d) (show 1 < (2:ℕ) by decide)
    exact ⟨k,by nlinarith [show 0 < (2:ℕ)^k by positivity]⟩
  let k := Nat.find h
  have lo : m*d ≤ (2^k)^2 := Nat.find_spec h
  have hi : (2^k)^2 ≤ 4*(m*d) := by
    by_cases e : k = 0
    · rw [e];simp;have : 0 < m*d := by positivity
      omega
    have t : ¬ m*d ≤ (2^(k-1))^2 := Nat.find_min h (show k-1 < k by omega)
    have a : (2:ℕ)^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [a,mul_pow]
    omega

  intro s hs
  let l := (2^k)^2-m*d
  have each (x : s) : ∃ f : Q L → κ O, L.Grade O ((2*2^k)^2) f ∧ f x.val ≠ 0 ∧
      ∀ y : s, f y.val ≠ 0 → y = x := by
    obtain ⟨c,n,t⟩ := r x.val
    obtain ⟨f,u,v,z⟩ := hs _ x.property
    obtain ⟨i,ne⟩ := Function.ne_iff.mp (N.coord_ne T x.val)
    have a := (grade_scaled T t u).mul ((N.coord_grade T i).pow l)
    have eq : 4*m*d+4*l = (2*2^k)^2 := by
      rw [mul_assoc,← mul_add,show m*d+l = _ from Nat.add_sub_of_le lo,mul_pow];rfl
    rw [eq] at a
    exact ⟨_,a,mul_ne_zero (mul_ne_zero (pow_ne_zero _ n) v) (pow_ne_zero _ ne),fun y b =>
      Subtype.ext (z _ y.property (right_ne_zero_of_mul (left_ne_zero_of_mul b)))⟩
  choose f u v z using each
  have li := Interp.independent (t := fun i : s => i.val) v z
  let : NeZero (2*2^k) := ⟨by positivity⟩
  have e : O.valuation ((2*2^k:ℕ) : ℂ) = 1 := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,T.two,one_pow,one_mul]
  have a := grade_bound T (even_two.mul_right _) e u li
  rw [Fintype.card_coe,show (2*2^k)^4 = 16*((2^k)^2)^2 by ring] at a
  exact a.trans (by nlinarith [Nat.pow_le_pow_left hi 2])

end BitGenusCM.Periods
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.grade_capacity
