module

public import BitGenusRosati

@[expose] public section

/-! The sharp lower bound for the trace of f†f. The equality case
recovers a polarized integral isomorphism from just one nonzero map.
No inverse, degree formula or compatibility of pairings is required. -/
noncomputable section
namespace BitGenusRosati
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceDualLattice LPPDeligneFrobenius LPPWeilBox LPPNativeDeligne
open LPPIntegralTrace LPPIntegralNormUnits LPPInvertibleLattice
open LPPPolarizedInvolution BitGenusDelignePolarization
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10500
set_option synthInstance.maxHeartbeats 900000

variable {p : ℕ} {a b : ℤ} (R : Regular p a b) {I J : Pairs p a b}

theorem integral_scalar (M : Hom I I) (t : CM p a b)
    (h : ∀ x, (M x).val = t * x.val) : IsIntegral ℤ t := by
  obtain ⟨v,rfl⟩ := coefficientInOrder I.1 t (fun x hx => (h ⟨x,hx⟩) ▸ (M ⟨x,hx⟩).property)
  let : Module.Finite ℤ (Order p a b) := Module.Finite.of_basis (LPPIntegralDiscriminant.fullBasis _ _ _)
  let e : Order p a b →ₐ[ℤ] CM p a b :=
    { toRingHom := includeInt (p:ℤ) a b
      commutes' := by
        intro z
        change includeInt (p:ℤ) a b (algebraMap ℤ (Order p a b) z) = algebraMap ℤ (CM p a b) z
        simpa only [Int.cast_id, RingHom.comp_apply] using
          (map_intCast ((includeInt (p:ℤ) a b).comp (algebraMap ℤ (Order p a b))) z).trans
            (map_intCast (algebraMap ℤ (CM p a b)) z).symm }
  exact (IsIntegral.of_finite ℤ v).map e

include R in
theorem scalar_trace (M : Hom I I) (t : CM p a b)
    (h : ∀ x, (M x).val = t * x.val) :
    (LinearMap.trace ℤ I.1.ideal M : ℚ) = Algebra.trace ℚ (CM p a b) t := by
  let i := inclusionZ p a b I.1.ideal
  let : IsLocalizedModule ℤ⁰ i := latticeLocalization R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  let B := latticeBasis R I
  let Q := B.ofIsLocalizedModule ℚ ℤ⁰ i
  let T := Algebra.lmul ℚ (CM p a b) t
  have ht (x : I.1.ideal) : T (i x) = i (M x) := (h x).symm
  rw [Algebra.trace_apply,LinearMap.trace_eq_matrix_trace ℤ B,LinearMap.trace_eq_matrix_trace ℚ Q]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (B.repr (M (B j)) j : ℚ) = Q.repr (T (Q j)) j
  dsimp only [Q]
  rw [Module.Basis.ofIsLocalizedModule_apply,ht,Module.Basis.ofIsLocalizedModule_repr_apply]
  rfl

def ratio (I J : Pairs p a b) (c : (CM p a b)ˣ) : CM p a b :=
  dualScalar I J c * (c : CM p a b)

theorem ratio_spec (I J : Pairs p a b) (c : (CM p a b)ˣ) :
    ratio I J c * (J.1.beta : CM p a b) = (scalarNorm c : CM p a b) * I.1.beta := by
  change bar p a b c * I.1.beta * (↑J.1.beta⁻¹ : CM p a b) * c * J.1.beta =
    (c : CM p a b) * bar p a b c * I.1.beta
  linear_combination (bar p a b c * I.1.beta * c) * J.1.beta.inv_mul

theorem ratio_real (I J : Pairs p a b) (c : (CM p a b)ˣ) :
    bar p a b (ratio I J c) = ratio I J c := by
  have he := congrArg (bar p a b) (ratio_spec I J c)
  rw [map_mul,map_mul,scalarNorm_real,show bar p a b J.1.beta = J.1.beta from J.1.real,
    show bar p a b I.1.beta = I.1.beta from I.1.real,← ratio_spec] at he
  exact J.1.beta.isUnit.mul_left_inj.mp he

include R in
theorem ratio_positive (I J : Pairs p a b) (c : (CM p a b)ˣ) : Positive (ratio I J c) := by
  intro σ
  have h := positive_product R (scalarNorm_real c) I.1.real (scalarNorm_pos R c) I.2 σ
  rw [← ratio_spec I J c, map_mul,Complex.mul_re,real_image R J.1.real σ,mul_zero,sub_zero] at h
  exact pos_of_mul_pos_left h (J.2 σ).le

def weight (f : Hom I J) : ℤ := LinearMap.trace ℤ _ ((adjoint R f).comp f)

theorem ratio_action (f : Hom I J) (c : (CM p a b)ˣ)
    (h : ∀ x, (f x).val = (c : CM p a b) * x.val) (x : I.1.ideal) :
    (((adjoint R f).comp f) x).val = ratio I J c * x.val := by
  rw [LinearMap.comp_apply,adjoint_scalar R f c h,h,ratio,mul_assoc]

theorem ratio_one (f : Hom I J) (c : (CM p a b)ˣ)
    (h : ∀ x, (f x).val = (c : CM p a b) * x.val) (small : weight R f ≤ 4) :
    ratio I J c = 1 := by
  apply BitGenusTraceMinimum.cm R _ (integral_scalar _ _ (ratio_action R f c h))
    (ratio_real I J c) (ratio_positive R I J c)
  rw [← scalar_trace R _ _ (ratio_action R f c h)]
  unfold weight at small
  exact_mod_cast small

theorem equality (f : Hom I J) (c : (CM p a b)ˣ)
    (h : ∀ x, (f x).val = (c : CM p a b) * x.val) (small : weight R f ≤ 4) :
    Function.Bijective f ∧ ∀ x y, pol R J (f x) (f y) = pol R I x y := by
  have one := ratio_one R f c h small
  have l : Function.LeftInverse (adjoint R f) f := by
    intro x
    apply Subtype.ext
    exact (ratio_action R f c h x).trans (by rw [one,one_mul])
  have r : Function.RightInverse (adjoint R f) f := by
    intro y
    apply Subtype.ext
    rw [h,adjoint_scalar R f c h,← mul_assoc,mul_comm (c:CM p a b)]
    change ratio I J c * y.val = _
    rw [one,one_mul]
  exact ⟨⟨l.injective,r.surjective⟩,fun x y => by rw [← adjoint_spec R f (f x) y,l x]⟩

/-- The comparison required from the geometry can be one-directional.
Four is twice the intersection of a principal theta curve with itself. -/
def SmallMap (I J : Pairs p a b) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : Hom I J, f ≠ 0 ∧ Intertwines f n ∧ weight R f ≤ 4

theorem isometry [Fact p.Prime] (ord : ¬(p:ℤ)∣b) (reg : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (m : SmallMap R I J) : BitGenusDelignePolarization.Isometry R I J := by
  obtain ⟨n,hn,f,nz,h,le⟩ := m
  obtain ⟨c,hc⟩ := scalar R ord reg f nz hn h
  obtain ⟨bij,pair⟩ := equality R f c hc le
  exact ⟨n,hn,LinearEquiv.ofBijective f bij,h,pair⟩

end BitGenusRosati
set_option linter.hashCommand false in
#print axioms BitGenusRosati.isometry
