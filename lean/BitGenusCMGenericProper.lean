module

public import BitGenusCMExceptional

@[expose] public section

/-! Proper intersection away from finitely many translations implies proper intersection everywhere away from zero. -/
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
variable (ord : ¬ (p:ℤ) ∣ b)
include ord
theorem proper_generic (h : (exceptional D J).Finite) : ProperIntersections D J := by
  let := infinite_periodic D J ord
  let := residue_closed D.place.V
  intro t ne
  by_contra inf
  have f := all_finite D J ord h ne
  let B := exceptional D J ∪ Neg.neg '' exceptional D J
  have fb : B.Finite := h.union (h.image _)
  have g : ∀ u, u ∉ B → (slice D J u).Finite :=
    fun _ e => not_not.mp fun a => e (.inl a)
  obtain ⟨u,hu,k⟩ := Incidence.avoid (S := support D J) fb
    (fun u w => covers D J ord (g u w)) (fun u w => finite_common D J ord (g u w))
    (f.union (f.image Neg.neg))
  have gn : (slice D J (-u)).Finite :=
    not_not.mp fun a => hu (.inr ⟨-u,a,neg_neg _⟩)
  let T := frame D J
  obtain ⟨H,p,q⟩ := T.pair_square (representative D J u)
  obtain ⟨y,hy,r⟩ := HomRing.meets_slice T.regular T.finite_indices T.linear (embed D J t) inf p q
  change y + embed D J u ∈ projectiveTheta D J ∨ y - embed D J u ∈ projectiveTheta D J at r
  have s : y ∈ slice D J t := hy
  have v (x) (e : embed D J x = y) : x ∈ common D J t := by
    exact ⟨(support_embed D J x).mp (e.symm ▸ s.1),(support_embed D J _).mp
      (by rw [map_add,e];exact s.2)⟩
  rcases r with a|a
  · obtain ⟨x,e⟩ := descends D J ord (g u hu) (y := y) ⟨s.1,a⟩
    exact k x (.inl (v x e)) ((support_embed D J _).mp (by rw [map_add,e];exact a))
  · rw [sub_eq_add_neg,← map_neg] at a
    obtain ⟨x,e⟩ := descends D J ord gn (y := y) ⟨s.1,a⟩
    apply k (-x) (.inr ⟨x,v x e,rfl⟩)
    rw [← support_neg,neg_add,neg_neg,← support_embed,map_add,e]
    exact a
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.proper_generic
