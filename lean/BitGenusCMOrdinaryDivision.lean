module

public import BitGenusCMFrobeniusDivision

@[expose] public section

/-! Taking adjoints supplies the other half of the divisibility test.
Coprimality in the ordinary order removes both powers. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPDeligneFrobenius
open BitGenusPowerIsometry BitGenusCM.Projective
open LPPInvertibleLattice LPPQuarticRealSubfield
open scoped nonZeroDivisors
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p : ℕ} {a b : ℤ} {I J L : Pairs p a b} {c d : CM p a b}
open LPPNativeDeligne BitGenusRosati LPPWeilBox
open LPPIntegralFrobenius LPPIntegralTrace LPPPrincipalLattice
variable (R : Regular p a b) {m : ℕ}

abbrev ver (I : Pairs p a b) := verschiebungI p a b I.1.ideal

theorem pol_swap (x y : I.1.ideal) : pol R I x y = -(pol R I y x) := by
  have h := principal_alternating R.large R.box R.regular I.1 (x+y)
  rw [map_add (principal R.large R.box R.regular I.1),LinearMap.add_apply,map_add,map_add,
    principal_alternating,principal_alternating,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem adjoint_twice (f : Hom I J) : adjoint R (adjoint R f) = f := by
  ext x
  apply congrArg Subtype.val
  apply (pol R J).injective
  apply LinearMap.ext
  intro y
  rw [adjoint_spec,pol_swap R x,adjoint_spec,pol_swap R (f x)]

theorem adjoint_pow (x y : I.1.ideal) (k : ℕ) :
    pol R I ((ver I ^ k) x) y = pol R I x ((integral I ^ k) y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,pol_swap R,pow_succ,mul_apply_eq_comp,← ih,pol_swap R ((ver I ^ k) x) (integral I y)]
    exact congrArg Neg.neg (principal_adjoint R.large R.box R.regular I.1 y _).symm

theorem ver_division (f g : Hom I J) {k : ℕ}
    (e : ∀ x, m • g x = f ((integral I ^ k) x)) (y : J.1.ideal) :
    m • adjoint R g y = (ver I ^ k) (adjoint R f y) := by
  apply (pol R I).injective
  apply LinearMap.ext
  intro x
  rw [map_nsmul,LinearMap.smul_apply,adjoint_spec,adjoint_pow,adjoint_spec,← e,map_nsmul]

theorem ordinary_combine [Fact p.Prime] (ord : ¬(p:ℤ) ∣ b)
    {k l : ℕ} (x y z : I.1.ideal) (h : m • y = (integral I ^ k) x)
    (g : m • z = (ver I ^ l) x) : ∃ w : I.1.ideal, m • w = x := by
  let F := unitRoot (p:ℤ) a b
  let V := conjugateRoot (p:ℤ) a b
  have fp (n : ℕ) : (integral I ^ n) x = F^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_smul];rfl
  have vp (n : ℕ) : (ver I ^ n) x = V^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_smul];rfl
  obtain ⟨u,v,e⟩ := (show IsCoprime (F^k) (V^l) from (ordinaryCoprime Fact.out ord).pow)
  exact ⟨u • y + v • z,by rw [smul_add,smul_comm m u,smul_comm m v,h,g,fp,vp,← mul_smul,
    ← mul_smul,← add_smul,e,one_smul]⟩

theorem remove_denominator [Fact p.Prime] (ord : ¬(p:ℤ) ∣ b)
    (h : Sends I J c) (g : Sends J I d) (dual : g.lattice = adjoint R h.lattice)
    (hm : 0 < m) (a : ∀ z, m • z = 0 → h.induced z = 0)
    (b : ∀ z, m • z = 0 → g.induced z = 0) :
    ∃ f : Hom J I, ∀ x, m • f x = g.lattice x := by
  obtain ⟨k,u,hu⟩ := h.frob_division R hm a
  obtain ⟨l,v,hv⟩ := g.frob_division R hm b
  apply divide_hom hm
  intro x
  have q := ver_division R h.lattice u hu x
  rw [← dual] at q
  have r := hv x
  rw [show g.lattice ((integral J ^ l) x) = _ from g.intertwines l x] at r
  exact ordinary_combine ord _ _ _ r q

end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.remove_denominator
