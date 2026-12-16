module

public import BitGenusCMContraction

@[expose] public section

/-! Faithful projective realization of the full periodic group, including p-primary torsion. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open Periods.Normalized


theorem lift : Similitude.Lift (sectionData D J) (frobSim J D.choice) :=
  ⟨frame D J,(Fact.out : p.Prime).odd_of_ne_two (by have := R.large; omega),
    ΦΨ D.choice,frobenius_values D J⟩

def representative (x : A J) : Q (surface D J) :=
  ⟨(surface D J).lift (points D.choice J x),rational_points D J ((surface D J).proj_lift _)⟩

theorem rep_proj (x : A J) :
    (surface D J).proj (representative D J x).val = points D.choice J x :=
  (surface D J).proj_lift _

abbrev ProjectiveSurface := (frame D J).Surface

def embed : A J →+ ProjectiveSurface D J where
  toFun x := (frame D J).uniformize (representative D J x)
  map_zero' := by
    rw [← map_zero (frame D J).uniformize]
    exact (frame D J).descends _ _ (by rw [rep_proj,map_zero]; exact (map_zero _).symm)
  map_add' x y := by
    rw [← map_add]
    apply (frame D J).descends
    rw [rep_proj,map_add]
    exact (map_add (surface D J).proj (representative D J x).val
      (representative D J y).val).trans (congrArg₂ (· + ·) (rep_proj D J x) (rep_proj D J y)) |>.symm

theorem embed_eq {x : A J} {y : Q (surface D J)}
    (e : (surface D J).proj y.val = points D.choice J x) :
    embed D J x = (frame D J).uniformize y :=
  (frame D J).descends _ _ ((rep_proj D J _).trans e.symm)

theorem rep_iter (x : A J) (n : ℕ) :
    (surface D J).proj (((frobSim J D.choice).act^[n] (representative D J x)).val) =
      (φ D.choice J)^[n] (points D.choice J x) := by
  induction n with
  | zero => exact rep_proj D J x
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih,φ_proj]
    rfl

theorem injective (ord : ¬ (p:ℤ) ∣ b) : Function.Injective (embed D J) := by
  let := characteristic D
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,hn,e⟩ := (points_image D.choice J ord (points D.choice J x)).mp ⟨x,rfl⟩
  have h := (lift D J).periodic (z := representative D J x) hx hn
    ((rep_iter D J x n).trans (e.trans (rep_proj D J x).symm))
  exact points_injective D.choice J ((rep_proj D J x).symm.trans (h.trans (map_zero _).symm))

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.injective
