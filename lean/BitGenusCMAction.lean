module

public import BitGenusCMPeriods
public import BitGenusPeriodic

@[expose] public section

/-! Complex multiplication acts on the torus. The Frobenius lift is
a Hermitian similitude and its two tangent eigenvalues lie in the
maximal ideal at the chosen Witt place. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open LPPIntegralFrobenius
namespace CM
variable (C : CMChoice R) (J : Pairs p a b)

def diagonal (x : LPPIntegralClass.CM p a b) : Module.End ℂ V where
  toFun z := WithLp.toLp 2 (fun i => σ C i x * z i)
  map_add' z w := by
    apply PiLp.ext
    intro i
    exact mul_add _ _ _
  map_smul' r z := by
    apply PiLp.ext
    intro i
    exact mul_left_comm _ _ _

theorem component (x : LPPIntegralClass.CM p a b) (z : V) (i : Fin 2) :
    diagonal C x z i = σ C i x * z i := rfl

theorem diagonal_mul (x y : LPPIntegralClass.CM p a b) (z : V) :
    diagonal C (x*y) z = diagonal C x (diagonal C y z) := by
  apply PiLp.ext
  intro i
  rw [component,component,component,map_mul,mul_assoc]

theorem diagonal_one (z : V) : diagonal C 1 z = z := by
  apply PiLp.ext
  intro i
  rw [component,map_one,one_mul]

theorem diagonal_sub (x y : LPPIntegralClass.CM p a b) (z : V) :
    diagonal C (x-y) z = diagonal C x z - diagonal C y z := by
  apply PiLp.ext
  intro i
  change σ C i (x-y) * z i = σ C i x * z i - σ C i y * z i
  rw [map_sub,sub_mul]

theorem diagonal_unit {x : LPPIntegralClass.CM p a b} (hx : IsUnit x) :
    Function.Bijective (diagonal C x) := by
  obtain ⟨u,rfl⟩ := hx
  have l (z : V) : diagonal C (↑u⁻¹) (diagonal C (↑u) z) = z := by
    rw [← diagonal_mul,Units.inv_mul,diagonal_one]
  have r (z : V) : diagonal C (↑u) (diagonal C (↑u⁻¹) z) = z := by
    rw [← diagonal_mul,Units.mul_inv,diagonal_one]
  exact ⟨Function.LeftInverse.injective l,Function.RightInverse.surjective r⟩

theorem diagonal_vector (x y : LPPIntegralClass.CM p a b) :
    diagonal C x (vector C J y) = vector C J (x*y) := by
  apply PiLp.ext
  intro i
  rw [component,vector_apply,vector_apply,map_mul,mul_left_comm]

theorem diagonal_period (r : Order p a b) (x : J.1.ideal) :
    diagonal C (includeInt (p:ℤ) a b r) ((periods C J).ι x) = (periods C J).ι (r • x) := by
  change diagonal C _ (vector C J x.val) = vector C J ((r • x : J.1.ideal).val)
  rw [diagonal_vector,Submodule.coe_smul_of_tower,Algebra.smul_def]

theorem diagonal_adjoint (x : LPPIntegralClass.CM p a b) (z w : V) :
    inner ℂ (diagonal C x z) w = inner ℂ z (diagonal C (bar p a b x) w) := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply,RCLike.inner_apply,component,component,map_mul,embedding_conjugate R]
  ring

def onTorus (r : Order p a b) : (periods C J).Torus →+ (periods C J).Torus :=
  QuotientAddGroup.map _ _ (diagonal C (includeInt (p:ℤ) a b r)).toAddMonoidHom (by
    rintro _ ⟨x,rfl⟩
    exact ⟨r • x,(diagonal_period C J r x).symm⟩)

theorem onTorus_proj (r : Order p a b) (v : V) :
    onTorus C J r ((periods C J).proj v) =
      (periods C J).proj (diagonal C (includeInt (p:ℤ) a b r) v) := rfl

def Φ := diagonal C (rationalRoot p a b)
def φ := onTorus C J (unitRoot (p:ℤ) a b)
def ψ := onTorus C J (conjugateRoot (p:ℤ) a b)

theorem φ_proj (z : V) : φ C J ((periods C J).proj z) = (periods C J).proj (Φ C z) := rfl

theorem φ_iterate (n : ℕ) (z : V) :
    (φ C J)^[n] ((periods C J).proj z) =
      (periods C J).proj (diagonal C (rationalRoot p a b ^ n) z) := by
  induction n with
  | zero => rw [pow_zero,diagonal_one]; rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,φ_proj,pow_succ',diagonal_mul]; rfl

theorem norm_root : bar p a b (rationalRoot p a b) * rationalRoot p a b = (p : LPPIntegralClass.CM p a b) := by
  rw [bar,rationalRoot,conjugationInt,integralConjRoot,mul_comm,← map_mul,rootProduct]
  simp

theorem hermitian (z w : V) : inner ℂ (Φ C z) (Φ C w) = p * inner ℂ z w := by
  rw [Φ,diagonal_adjoint,← diagonal_mul,norm_root]
  have e : diagonal C (p : LPPIntegralClass.CM p a b) w = (p:ℂ) • w := by
    apply PiLp.ext
    intro i
    rw [component,map_natCast]
    rfl
  rw [e,inner_smul_right]

theorem φψ (t : (periods C J).Torus) : φ C J (ψ C J t) = p • t ∧ ψ C J (φ C J t) = p • t := by
  obtain ⟨z,rfl⟩ := (periods C J).proj_onto t
  have e : diagonal C (p : LPPIntegralClass.CM p a b) z = p • z := by
    apply PiLp.ext
    intro i
    rw [component,map_natCast]
    exact (nsmul_eq_mul p (z i)).symm
  have prod : includeInt (p:ℤ) a b (conjugateRoot (p:ℤ) a b) * rationalRoot p a b =
      (p : LPPIntegralClass.CM p a b) := by
    simpa only [bar,rationalRoot,conjugationInt,integralConjRoot] using norm_root (p := p) (a := a) (b := b)
  rw [ψ,φ_proj,onTorus_proj,φ_proj,onTorus_proj,Φ,← diagonal_mul,← diagonal_mul,
    mul_comm (rationalRoot p a b),prod,e,map_nsmul]
  exact ⟨rfl,rfl⟩

theorem at_place [Fact p.Prime] (D : Common R) (i : Fin 2) :
    D.place.V.valuation (σ D.choice i (rationalRoot p a b)) < 1 := by
  have e := (D.positive (emb D.choice (root D.choice i))).mpr (im_pos D.choice i)
  have he : (quarticEquiv R.large R.box R.regular).symm (rationalRoot p a b) = pi p a b :=
    (quarticEquiv R.large R.box R.regular).symm_apply_eq.mpr (quarticEquivRoot R.large R.box R.regular).symm
  change D.place.V.valuation (emb D.choice _ ((quarticEquiv R.large R.box R.regular).symm _)) < 1
  rwa [he]

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.hermitian
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.at_place
