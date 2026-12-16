module

public import BitGenusCMFiniteReturn
public import BitGenusCMAllPoints
public import BitGenusCMSurfaceDimension

@[expose] public section

/-! Every isolated finite translate intersection on the surface is already captured by the periodic group. -/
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


open Projective
abbrev projectiveTheta := (frame D J).thetaLocus
def slice (t : A J) := {y | y ∈ projectiveTheta D J ∧ y + embed D J t ∈ projectiveTheta D J}

theorem support_embed (x : A J) : embed D J x ∈ projectiveTheta D J ↔ x ∈ support D J :=
  ((frame D J).locus (representative D J x)).trans (support_iff D J (rep_proj D J x)).symm

variable (ord : ¬ (p:ℤ) ∣ b)
include ord
theorem descends {t : A J} (fin : (slice D J t).Finite)
    {y : ProjectiveSurface D J} (hy : y ∈ slice D J t) : ∃ x, embed D J x = y := by
  let := characteristic D
  obtain ⟨m,h⟩ := (lift D J).stability
  obtain ⟨u,e⟩ := tame_two D J ord ((surface D J).half_period m)
  let z := (surface D J).hpoint m
  have v : embed D J u = (frame D J).uniformize z := embed_eq D J e.symm
  have two : (frame D J).uniformize z + (frame D J).uniformize z = 0 := by
    rw [← map_add, (surface D J).hp_twice,(frame D J).per_zero]
  exact (image_iff D J ord y).mpr (finite_return (Fr D J) (projectiveTheta D J)
    (lift D J).power_inj two h ((image_iff D J ord _).mp ⟨u,v⟩)
    ((image_iff D J ord _).mp ⟨t,rfl⟩) fin hy)

theorem slice_nonempty (t : A J) : (slice D J t).Nonempty :=
  (frame D J).meets_translate (wide D J ord) (representative D J t)

theorem covers {t : A J} (fin : (slice D J t).Finite) :
    ∃ x, x ∈ support D J ∧ x+t ∈ support D J := by
  obtain ⟨y,hy⟩ := slice_nonempty D J ord t
  obtain ⟨x,rfl⟩ := descends D J ord fin hy
  refine ⟨x,(support_embed D J _).mp hy.1,(support_embed D J _).mp ?_⟩
  rw [map_add]
  exact hy.2

theorem at_most {t : A J} (fin : (slice D J t).Finite) (x : Fin 3 → A J)
    (inj : Function.Injective x) (ix : ∀ i, x i ∈ support D J ∧ x i+t ∈ support D J) : False := by
  apply (frame D J).proper (wide D J ord) (representative D J t) fin
    (representative D J ∘ x) ((injective D J ord).comp inj)
  intro i
  rw [map_add]
  exact ⟨(support_embed D J _).mpr (ix i).1, (map_add (embed D J) (x i) t) ▸
    (support_embed D J _).mpr (ix i).2⟩
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.at_most
