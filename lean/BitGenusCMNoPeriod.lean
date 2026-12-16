module

public import BitGenusCMProperIntersections

@[expose] public section

/-! One proper half-period slice kills every translational symmetry. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open Periods.Normalized


open Projective
def Invariant (t : A J) := ∀ y ∈ projectiveTheta D J, y + embed D J t ∈ projectiveTheta D J

theorem inv_support {t : A J} (h : Invariant D J t) {x : A J} (hx : x ∈ support D J) :
    x+t ∈ support D J := by
  rw [← support_embed,map_add]
  exact h _ ((support_embed D J x).mpr hx)

variable (ord : ¬ (p:ℤ) ∣ b)
include ord

theorem moving_half : ∃ v, v+v = 0 ∧ ¬ Invariant D J v := by
  obtain ⟨z,hz,unit⟩ := (sectionData D J).value_unit
  obtain ⟨x,hx⟩ := tame_two D J ord hz
  have xx : x+x = 0 := by
    apply points_injective D.choice J
    rw [map_add,hx,← two_smul ℕ,map_zero,hz]
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (odd D J).card by rw [six];decide)
  let a := branches D J ord u
  have aa := (branches_image D J ord a).mp ⟨u,rfl⟩
  refine ⟨x-a,by rw [sub_add_sub_comm,xx,aa,sub_zero],fun h => ?_⟩
  have c : a + (x-a) ∈ support D J := inv_support D J h (forced D J ord hu)
  rw [add_sub_cancel] at c
  exact one_ne_zero (unit.symm.trans ((support_iff D J hx.symm).mp c))

theorem no_period {v : A J} (two : v+v = 0) (fin : (slice D J v).Finite)
    {t : A J} (h : Invariant D J t) : t = 0 := by
  have inf : (projectiveTheta D J).Infinite := section_infinite D J ord (frame D J).linear
  have nv : ¬Invariant D J v := fun f => inf (fin.subset (fun x hx => ⟨hx,f x hx⟩))
  have ne : v ≠ 0 := fun e => nv (fun x hx => by rw [e,map_zero,add_zero]; exact hx)
  obtain ⟨u,_,hu,hv⟩ := forced_pairs D J ord v ne two
  have a : u+v+v ∈ support D J := by rw [add_assoc,two,add_zero]; exact hu
  have b : u+t+v ∈ support D J := by rw [add_right_comm]; exact inv_support D J h (x := u+v) hv
  by_contra e
  have nt : t ≠ v := fun ht => nv (ht ▸ h)
  apply at_most D J ord fin ![u,u+v,u+t]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ne,e,nt,Ne.symm nt]
  · intro i
    fin_cases i
    · exact ⟨hu,hv⟩
    · exact ⟨hv,a⟩
    · exact ⟨inv_support D J h (x := u) hu,b⟩
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.no_period
