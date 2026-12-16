module

public import BitGenusCMInvariant
public import BitGenusCMEigen

@[expose] public section

/-! A symmetric Frobenius-stable theta support on the actual group of periodic points. -/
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


theorem frobenius_values :
    ∃ (m : J.1.ideal) (a : κ D.place.V), a ≠ 0 ∧
      ∀ z ∈ (surface D J).rational, (sectionData D J).value (Φ D.choice z) =
        a * (red D.place.V (phase (half ((surface D J).ι m)) (-z)) *
          (sectionData D J).value (z+half ((surface D J).ι m))) ^ p := by
  let := characteristic D
  obtain ⟨m,c,u,_,e⟩ := (frobSim J D.choice).comparison (frame D J) (prime_small D)
    R.large (fun _ => contract D J) (ΦΨ D.choice)
  exact ⟨m,c,u,e⟩

theorem stable_half :
    ∃ w, ∀ z ∈ (surface D J).rational,
      (sectionData D J).value (Φ D.choice z + half ((surface D J).ι w)) = 0 ↔
      (sectionData D J).value (z + half ((surface D J).ι w)) = 0 := by
  let := characteristic D
  exact (frobSim J D.choice).invariant (frame D J) (prime_small D) R.large
    (fun _ => contract D J) (ΦΨ D.choice)

variable (ord : ¬ (p:ℤ) ∣ b)
include ord in
theorem shift_exists : ∃ t : A J, t+t = 0 ∧
    ∀ x, F J x + t ∈ support D J ↔ x+t ∈ support D J := by
  obtain ⟨w,hw⟩ := stable_half D J
  obtain ⟨t,ht⟩ := tame_two D J ord ((surface D J).half_period w)
  refine ⟨t,?_,fun x => ?_⟩
  · apply points_injective D.choice J
    rw [map_add,ht,← two_smul ℕ,map_zero]
    exact (surface D J).half_period w
  · let z := (surface D J).lift (points D.choice J x)
    have e : (surface D J).proj z = points D.choice J x := (surface D J).proj_lift _
    have a : (surface D J).proj (Φ D.choice z) = points D.choice J (F J x) := by
      rw [points_F,← e,φ_proj]
    rw [support_iff D J (x := F J x + t) (z := Φ D.choice z + half ((surface D J).ι w))
      (by rw [map_add,map_add,a,ht]),support_iff D J (x := x+t)
      (z := z + half ((surface D J).ι w)) (by rw [map_add,map_add,e,ht])]
    exact hw z (rational_points D J e)

def offset := (shift_exists D J ord).choose

theorem offset_two : offset D J ord + offset D J ord = 0 := (shift_exists D J ord).choose_spec.1

def divisor : Set (A J) := {x | x + offset D J ord ∈ support D J}

theorem divisor_F (x : A J) : F J x ∈ divisor D J ord ↔ x ∈ divisor D J ord :=
  (shift_exists D J ord).choose_spec.2 x

theorem divisor_neg (x : A J) : -x ∈ divisor D J ord ↔ x ∈ divisor D J ord := by
  have e : -offset D J ord = offset D J ord := (neg_eq_of_add_eq_zero_left (offset_two D J ord))
  change -x + offset D J ord ∈ support D J ↔ x + offset D J ord ∈ support D J
  rw [← support_neg D J (x + _),neg_add,e]

theorem divisor_forced {t : Characteristic} (ht : t ∈ odd D J) :
    branches D J ord t - offset D J ord ∈ divisor D J ord := by
  change branches D J ord t - offset D J ord + offset D J ord ∈ support D J
  rw [sub_add_cancel]
  exact forced D J ord ht

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.divisor_F
