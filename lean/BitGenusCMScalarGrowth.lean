module

public import BitGenusCMHermitianSum
public import BitGenusCMGraphScalar
public import BitGenusCMTransportGrowth

@[expose] public section

/-! Every nonzero integral CM scalar has a graph of quadratic growth
in the product of the two original projective models. -/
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

open BitGenusPeriodic LPPInvertibleLattice
open scoped nonZeroDivisors
namespace CM
variable (C : CMChoice R) {I J : Pairs p a b} (c : (LPPIntegralClass.CM p a b)ˣ)
open BitGenusRosati
open Periods Normalized Projective

variable (h : Sends I J c)
def scalarTransport (h : Sends I J c) : (periods C I).Transport (periods C J) where
  lin := across C c I J
  per x := ⟨h.lattice x,across_vector C c I J x.val⟩

def selfTransport {s : LPPIntegralClass.CM p a b} (g : Sends I I s) :
    (periods C I).Transport (periods C I) where
  lin := diagonal C s
  per x := ⟨g.lattice x,diagonal_vector C I s x.val⟩

theorem transport_point (x : A I) (y : Q (periods C I))
    (e : (periods C I).proj y.val = points C I x) :
    (periods C J).proj ((scalarTransport C c h).pt y).val = points C J (h.induced x) := by
  change (periods C I).proj y.val = torsionMap C I x.val at e
  change (periods C J).proj (across C c I J y.val) = torsionMap C J (h.quotient x.val)
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) x.val
  have b : residue I z = x.val := hz
  rw [← b,torsion_apply] at e
  rw [← b,h.value,torsion_apply,← across_vector C c I J]
  rw [← sub_eq_zero,← map_sub,← map_sub,proj_zero]
  rw [← sub_eq_zero,← map_sub,proj_zero] at e
  obtain ⟨m,t⟩ := e
  exact ⟨h.lattice m,by rw [← t];exact (across_vector C c I J m.val).symm⟩

variable [Fact p.Prime] (D : Common R)
theorem scalar_growth :
    Growth (tensor (coords D I) (fun x => coords D J (h.induced x))) := by
  obtain ⟨s,m,n,hm,_,hs,e⟩ := across_balanced D.choice c h
  let A := scalarTransport D.choice c h
  let B := selfTransport D.choice hs
  have k : A.Balanced B m n := e
  have u := k.growth (frame D I) (frame D J) hm
  refine u.reindex (representative D I) ?_
  choose a ha t using coords_rep D I
  have g (x : BitGenusPeriodic.A I) : ∃ b : κ D.place.V, b ≠ 0 ∧
      coords D J (h.induced x) = b • (sectionData D J).coord (A.pt (representative D I x)) := by
    rw [coords,embed_eq D J (transport_point D.choice c h x _ (rep_proj D I x))]
    exact (frame D J).model.param_vec _
  choose b hb v using g
  intro x
  refine ⟨fun y => (a y * b y)⁻¹,inv_ne_zero (mul_ne_zero (ha x) (hb x)),fun i => ?_⟩
  let W := tensor (sectionData D I).coord (fun z => (sectionData D J).coord (A.pt z))
  convert Rep.coord (fun x => W (representative D I x)) i using 1
  funext y
  simp only [W,tensor,t,v,Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm (a y) _ (b y),inv_mul_cancel_left₀ (mul_ne_zero (ha _) (hb _))]

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.scalar_growth
