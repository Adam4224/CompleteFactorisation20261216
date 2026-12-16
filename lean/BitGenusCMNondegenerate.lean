module

public import BitGenusCMControl

@[expose] public section

/-! Nondegenerate reduction on the entire rational quotient of each
polarized CM lattice, at the actual prime supplied by the Witt embedding. -/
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

theorem sixteen : (16 : κ D.place.V) ≠ 1 := by
  let : CharP (κ D.place.V) p := characteristic D
  have hn : ¬p ∣ 15 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := R.large; omega)
  have h : (15 : κ D.place.V) ≠ 0 := by
    exact_mod_cast mt (CharP.cast_eq_zero_iff (κ D.place.V) p 15).mp hn
  intro e
  exact h (by linear_combination e)

theorem nondegenerate {x : V} (hx : x ∈ (surface D J).rational) :
    (sectionData D J).good x := by
  obtain ⟨_,control⟩ := controlled J D
  exact (sectionData D J).full (prime_two D) (sixteen D) (action_integral D.choice J)
    control (recovery J D) hx

theorem entire_domain : openLifts D J = (surface D J).rational :=
  le_antisymm (fun _ h => (show (sectionData D J).good _ from h).1)
    (fun _ h => nondegenerate D J h)

theorem entire_locus : locus D J = ⊤ := by
  apply top_unique
  intro x _
  rw [locus_iff D J ((surface D J).proj_lift (points D.choice J x)),entire_domain]
  exact rational_points D J (proj_lift _ _)

theorem kummer_nonzero (x : Q (surface D J)) : (sectionData D J).pair x ≠ 0 :=
  ((sectionData D J).pair_ne (prime_two D) x).mpr (nondegenerate D J x.property)

theorem off_translate (ord : ¬(p:ℤ) ∣ b) (x : A J) :
    ∃ t : Characteristic, x + branches D J ord t ∉ support D J := by
  let L := surface D J
  let z := L.lift (points D.choice J x)
  have e : L.proj z = points D.choice J x := L.proj_lift _
  obtain ⟨_,m,hm⟩ := nondegenerate D J (rational_points D J e)
  have ht : points D.choice J (branches D J ord (L.code m)) = L.proj (half (L.ι m)) :=
    (halves_tame D J ord _).choose_spec.trans (L.half_code _)
  have a : L.proj (z+half (L.ι m)) = points D.choice J (x+branches D J ord (L.code m)) := by
    rw [map_add,e,map_add,ht]
  exact ⟨L.code m,mt (support_iff D J a).mp hm⟩

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.nondegenerate
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.off_translate
