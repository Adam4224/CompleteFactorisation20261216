module

public import BitGenusNormIdeals
public import BitGenusNormClear
public import LPPFixedOrder
public import LPPCMCoefficients

@[expose] public section

/-! Astra 6.2. Every invertible lattice in the physical quartic order has
an integer multiple whose product with its conjugate is the extension of
the explicit ideal of determinants in the real trace order. -/
noncomputable section
namespace BitGenusNormPhysical
open LPPActualPicard LPPIntegralClass LPPPicardNormKernel LPPIntegralTrace
open LPPTraceDualLattice LPPPolarizedInvolution LPPWeilFieldModel
open LPPQuadraticOrder BitGenusNormIdeals BitGenusNormClear
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {p : ℕ} {a b : ℤ}
local notation "S" => FullOrder (p:ℤ) a b
local notation "O" => RealOrder a b
local notation "K" => CM p a b
local notation "j" => AlgHom.toRingHom (integralConj (p:ℤ) a b)
local notation "m" => rMap (p:ℤ) a b
local notation "t" => gen a b
local notation "n" => zMap a b (p:ℤ)

theorem conjugation_formula (x : S) : j x=BitGenusNormCoordinates.conjugate t n x := by
  let u := coordinate t n x 0
  let v := coordinate t n x 1
  have eq : x=m u+m v*unitRoot (p:ℤ) a b := (coordinateExpand t n x).symm
  calc
    _ = j (m u+m v*unitRoot (p:ℤ) a b) := congrArg j eq
    _ = m (u+v*traceRoot a b)+m (-v)*unitRoot (p:ℤ) a b := LPPFixedOrder.conjugate_explicit _ _ _ _ _
    _ = _ := by
      change m (u+v*t)+m (-v)*unitRoot (p:ℤ) a b=m (u+t*v)-m v*unitRoot (p:ℤ) a b
      rw [mul_comm v t,map_neg,neg_mul,sub_eq_add_neg]

theorem lattice_conjugate (J : Ideal S) :
    image (J.map j)=conjugateLattice (p:ℤ) a b (image J) := by
  ext x
  rw [memConjugate]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := (Ideal.mem_map_iff_of_surjective j (integralInvolutive (p:ℤ) a b).surjective).mp hz
    refine ⟨w,hw,?_⟩
    exact (conjugationInt (p:ℤ) a b (j w)).trans (congrArg (includeInt (p:ℤ) a b) (integralInvolutive _ _ _ w)) |>.symm
  · rintro ⟨w,hw,e⟩
    refine ⟨j w,Ideal.mem_map_of_mem _ hw,?_⟩
    change includeInt (p:ℤ) a b (integralConj (p:ℤ) a b w)=x
    rw [←conjugationInt]
    change includeInt (p:ℤ) a b w=conjugation (p:ℤ) a b x at e
    rw [e,conjugationInvolutive]

theorem cleared_norm (R : Regular p a b) (I : Ideals p a b) :
    ∃ d : ℤ, d≠0 ∧ ∃ J : Ideal S,
      image J=principal (d:K)*(I:RSpace p a b) ∧
      image ((normIdeal t n J).map m)=image J*conjugateLattice (p:ℤ) a b (image J) := by
  letI := domainOfRegular R.large R.box R.regular
  letI : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  obtain ⟨d,e,hd,he,J,H,hJ,_,prod⟩ := clear_pair I
  have nonzero : m ((d*e:ℤ):O)≠0 := by
    intro h
    have f := congrArg (LPPCMMajorOrder.fullMap R) h
    rw [map_intCast,map_intCast,map_zero] at f
    exact (mul_ne_zero hd he) (Int.cast_eq_zero.mp f)
  have integralNorm := exact_norm t n j conjugation_formula J H ((d*e:ℤ):O) nonzero
    (by simp only [map_intCast]) (by simpa only [map_intCast] using prod)
  exact ⟨d,hd,J,hJ,by rw [integralNorm,image_mul,lattice_conjugate]⟩
end BitGenusNormPhysical
set_option linter.hashCommand false in
#print axioms BitGenusNormPhysical.cleared_norm
