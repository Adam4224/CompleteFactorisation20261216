module

public import BitGenusCMSpecialization
public import BitGenusCMPoints

@[expose] public section

/-! Take the residue field at the common Witt place and restrict the
specialized theta zero set to the actual Frobenius-periodic group. -/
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

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open NumberField
open scoped NumberField

theorem prime_small : D.place.V.valuation p < 1 := by
  have hp : (p:ℤ) ∈ D.choice.place.asIdeal.under ℤ := by
    rw [above,Ideal.mem_span_singleton]
  change ((p:ℤ) : 𝓞 (Splitting p a b)) ∈ D.choice.place.asIdeal at hp
  have h := (D.place.integers _).2.mpr hp
  rw [show (((p:ℤ) : 𝓞 (Splitting p a b)) : Splitting p a b) =
    ((p:ℤ) : Splitting p a b) from map_intCast _ _,map_intCast,Int.cast_natCast] at h
  exact h

theorem characteristic : CharP (κ D.place.V) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),← red_nat]
  exact (red_eq_zero (val_nat _ _)).mpr (prime_small D)

theorem prime_two : D.place.V.valuation 2 = 1 := by
  let : CharP (κ D.place.V) p := characteristic D
  rw [val_two_iff]
  have hp := R.large
  have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact_mod_cast mt (CharP.cast_eq_zero_iff (κ D.place.V) p 2).mp h

abbrev surface := periods D.choice J
abbrev SectionData := (surface D J).Normalized D.place.V

def sectionData : SectionData D J := (normalized _ _).some

def support : Set (A J) :=
  {x | (sectionData D J).value ((surface D J).lift (points D.choice J x)) = 0}

theorem rational_points {x : A J} {z : V} (e : (surface D J).proj z = points D.choice J x) :
    z ∈ (surface D J).rational := by
  rw [rational,AddSubgroup.mem_comap,e,AddCommGroup.mem_torsion,isOfFinAddOrder_iff_zsmul_eq_zero,
    ← torsion_image]
  exact ⟨x.val,rfl⟩

theorem support_iff {x : A J} {z : V} (e : (surface D J).proj z = points D.choice J x) :
    x ∈ support D J ↔ (sectionData D J).value z = 0 := by
  exact ((sectionData D J).zero_congr (prime_two D) (rational_points D J e)
    (e.trans ((surface D J).proj_lift _).symm)).symm

theorem support_neg (x : A J) : -x ∈ support D J ↔ x ∈ support D J := by
  let z := (surface D J).lift (points D.choice J x)
  have h : (surface D J).proj z = points D.choice J x := (surface D J).proj_lift _
  rw [support_iff D J (x := -x) (z := -z) (by rw [map_neg,h,map_neg]),
    (sectionData D J).value_neg,support_iff D J h]

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.support_neg
