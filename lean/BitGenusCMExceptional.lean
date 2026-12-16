module

public import BitGenusCMThinAvoidance

@[expose] public section

/-! A finite exceptional set on the projective surface forces finite incidence everywhere on the lattice. -/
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


def exceptional : Set (A J) := {t | (slice D J t).Infinite}
def common (t : A J) := {x | x ∈ support D J ∧ x+t ∈ support D J}

variable (ord : ¬(p:ℤ) ∣ b)
include ord

theorem common_short {t : A J} (fin : (slice D J t).Finite)
    {x y z} (hx : x ∈ common D J t) (hy : y ∈ common D J t) (hz : z ∈ common D J t)
    (ne : x ≠ y) : z = x ∨ z = y := by
  by_contra! e
  apply at_most D J ord fin ![x,y,z]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ne,e.1,e.2,Ne.symm ne,Ne.symm e.1,Ne.symm e.2]
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz

theorem finite_common {t : A J} (fin : (slice D J t).Finite) :
    (common D J t).Finite := by
  refine Set.Finite.of_injOn ?_ (injective D J ord).injOn fin
  intro x hx
  exact ⟨(support_embed D J _).mpr hx.1,by rw [← map_add]; exact (support_embed D J _).mpr hx.2⟩

theorem boundary {t x y : A J} (ne : t ≠ 0)
    (hx : x ∈ common D J t) (hy : y ∈ common D J t)
    (good : y-x ∉ exceptional D J) : -y = x ∨ -y = x+t := by
  have f : (slice D J (y-x)).Finite := not_not.mp good
  apply common_short D J ord f
  · exact ⟨hx.1,by rw [add_sub_cancel];exact hy.1⟩
  · exact ⟨hx.2,by rw [add_right_comm,add_sub_cancel];exact hy.2⟩
  · exact ⟨(support_neg D J y).mpr hy.1,by
      rw [show -y+(y-x) = -x by abel,support_neg];exact hx.1⟩
  · simpa using ne

theorem all_finite (h : (exceptional D J).Finite) {t : A J} (ne : t ≠ 0) :
    (common D J t).Finite := by
  by_cases w : (common D J t).Nonempty
  · obtain ⟨x,hx⟩ := w
    apply (((h.image (fun y => y+x)).insert (-x)).insert (-(x+t))).subset
    intro y hy
    by_cases q : y-x ∈ exceptional D J
    · exact .inr (.inr ⟨y-x,q,sub_add_cancel _ _⟩)
    rcases boundary D J ord ne hx hy q with e|e
    · exact .inr (.inl (neg_eq_iff_eq_neg.mp e))
    · exact .inl (neg_eq_iff_eq_neg.mp e)
  exact (Set.finite_empty.subset fun y hy => False.elim (w ⟨y,hy⟩))
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.all_finite
