module

public import BitGenusCMGridSize

@[expose] public section

/-! Eventual periodicity on the full quotient, divisibility on its periodic
part and complete dyadic torsion in odd characteristic. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPDeligneFrobenius
open BitGenusPowerIsometry BitGenusCM.Projective
open LPPInvertibleLattice LPPQuarticRealSubfield
open scoped nonZeroDivisors
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable {p : ℕ} {a b : ℤ} (I : Pairs p a b)
variable (R : Regular p a b)
include R

theorem eventual {n : ℕ} (hn : 0 < n) (x : ambient I) (hx : n • x = 0) :
    ∃ k : ℕ, (ambientF I ^ k) x ∈ periodic (ambientF I) := by
  let : Finite (Killed (ambient I) n) := (Nat.card_ne_zero.mp
    (by rw [ambient_grid I hn R];positivity)).2
  let g := fun i : ℕ => (⟨(ambientF I ^ i) x,by rw [← map_nsmul,hx,map_zero]⟩ : Killed (ambient I) n)
  obtain ⟨i,j,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite g
  have step (i j : ℕ) (lt : i < j) (e : g i = g j) :
      (ambientF I ^ i) x ∈ periodic (ambientF I) := by
    refine ⟨j-i,by omega,?_⟩
    rw [← mul_apply_eq_comp,← pow_add,Nat.sub_add_cancel lt.le]
    exact congrArg Subtype.val e.symm
  rcases ne.lt_or_gt with a|a
  · exact ⟨_,step _ _ a h⟩
  exact ⟨_,step _ _ a h.symm⟩

theorem ambient_torsion (x : ambient I) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) x
  let i := inclusionZ p a b I.1.ideal
  let : IsLocalizedModule ℤ⁰ i := latticeLocalization R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  obtain ⟨⟨m,n⟩,e⟩ := IsLocalizedModule.surj ℤ⁰ i y
  change n.val • y = m.val at e
  refine ⟨n.val.natAbs,Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero n.property),?_⟩
  have h : n.val • residue I y = 0 := (Submodule.Quotient.mk_eq_zero
    (I.1.ideal.restrictScalars ℤ)).mpr (show n.val • y ∈ I.1.ideal by rw [e];exact m.property)
  change n.val.natAbs • residue I y = 0
  rw [← natCast_zsmul,Int.natCast_natAbs]
  rcases le_total 0 n.val with a|a
  · rwa [abs_of_nonneg a]
  rw [abs_of_nonpos a,neg_smul,h,neg_zero]

omit R in
theorem later (x : ambient I) {k l : ℕ} (e : (ambientF I ^ k) x ∈ periodic (ambientF I))
    (le : k ≤ l) : (ambientF I ^ l) x ∈ periodic (ambientF I) := by
  rw [← Nat.sub_add_cancel le,pow_add,mul_apply_eq_comp]
  exact (iterate_val I (l-k) ⟨_,e⟩) ▸ ((F I)^[l-k] ⟨_,e⟩).property

theorem periodic_div (n : ℕ) (hn : 0 < n) (x : A I) : ∃ y : A I, n • y = x := by
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) x.val
  let w := residue I ((n:ℚ)⁻¹ • z)
  have hw : n • w = x.val := by
    change residue I (n • ((n:ℚ)⁻¹ • z)) = _
    rw [smul_comm,unfrac hn];exact hz
  obtain ⟨m,hm,h⟩ := ambient_torsion I R w
  obtain ⟨k,hk⟩ := eventual I R hm w h
  obtain ⟨l,hl,e⟩ := x.property
  refine ⟨⟨_,later I w hk (Nat.le_mul_of_pos_left k hl)⟩,Subtype.ext ?_⟩
  change n • ((ambientF I)^(l*k)) w = x.val
  rw [← map_nsmul,hw,multiple _ e]

variable (odd : Odd p)
include odd

theorem dyadic_periodic (r : ℕ) (x : ambient I) (e : (2^r:ℕ) • x = 0) :
    x ∈ periodic (ambientF I) := by
  induction r generalizing x with
  | zero => simp only [pow_zero,one_smul] at e;rw [e];exact AddSubgroup.zero_mem _
  | succ r ih =>
    rw [pow_succ,mul_smul] at e
    obtain ⟨y,h⟩ := periodic_div I R 2 (by decide) ⟨_,ih _ e⟩
    have z : x-y.val+(x-y.val) = 0 := by
      have w : y.val + y.val = (2:ℕ) • x := by
        rw [two_smul] at h; exact congrArg Subtype.val h
      rw [sub_add_sub_comm,w,two_smul,sub_self]
    have t := (periodic (ambientF I)).add_mem (two_periodic I R odd ⟨_,z⟩) y.property
    change x-y.val+y.val ∈ periodic (ambientF I) at t
    rwa [sub_add_cancel] at t

theorem periodic_grid (r : ℕ) : Nat.card (Killed (A I) (2^r)) = (2^r)^4 := by
  let e : Killed (A I) (2^r) ≃ Killed (ambient I) (2^r) := {
    toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
    invFun x := ⟨⟨x.val,dyadic_periodic I R odd r x.val x.property⟩,Subtype.ext x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Nat.card_congr e).trans (ambient_grid I (by positivity) R)

end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.periodic_div
