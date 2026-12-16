module

public import EllipticLocalLatticeGlue

@[expose] public section

/-! Astra 6.2. The weighted comparison needs only realised prime-to-
characteristic quotients from one curve in each ordinary isogeny class.
It does not require mapping arbitrary curves back to integer lattices. -/
noncomputable section
namespace EllipticOrdinaryLocalMass
open Finset EllipticTraceExceptions EllipticClassNumberTarget EllipticOrdinaryTarget
open EllipticReducedKronecker EllipticGaussUnique EllipticGaussStabilizers
open EllipticFrobeniusForms EllipticDeligneOrientation EllipticLocalLatticeGlue
open scoped Classical BigOperators FastEllipticShortOrbits
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

abbrev Forms (p m : ℕ) := ↥(finiteForms (discriminant p m))
abbrev Curves (p m : ℕ) [Fact p.Prime] := EllipticOrdinaryDeligne.Curves p m

def reducedMatrix {p m : ℕ} (q : Forms p m) : EllipticOrdinaryDeligne.Models p m :=
  positiveFormEquiv.symm ⟨q.1,(membership.mp q.2).1,(membership.mp q.2).2.1⟩

lemma associated_exact {p m : ℕ} (q : Forms p m) :
    associated (reducedMatrix q).1=q.1 :=
  congrArg Subtype.val (positiveFormEquiv.apply_symm_apply ⟨q.1,(membership.mp q.2).1,
    (membership.mp q.2).2.1⟩)

/-- The outputs of the prime-to-characteristic quotient construction. The
two local comparisons are in coordinates on the literal reduced-form
lattices. No essential surjectivity on the curve side or inverse map
from arbitrary integral Frobenius morphisms is required. -/
structure PrimeToPQuotientData (p m : ℕ) [Fact p.Prime] where
  realised : Forms p m → Curves p m
  ifIso : ∀ q r, realised q=realised r →
    Nonempty (LocalChange p (reducedMatrix q).1 (reducedMatrix r).1)
  automorphism : ∀ q, FastEllipticShortOrbits.Auto (realised q) →
    LocalChange p (reducedMatrix q).1 (reducedMatrix q).1
  faithful : ∀ q, Function.Injective (fun f => (automorphism q f).map)

def LocalRealization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ m, FastEllipticPublished.centred p m →
    ordinaryTrace p m → Nonempty (PrimeToPQuotientData p m)

def OrdinaryMassLower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ m, FastEllipticPublished.centred p m →
    ordinaryTrace p m → (H (discriminant p m):ℝ)≤classMass p m

theorem realised_injective {p m : ℕ} [Fact p.Prime] (neg : discriminant p m<0)
    (D : PrimeToPQuotientData p m) : Function.Injective D.realised := by
  intro q r equal
  obtain ⟨L⟩ := D.ifIso q r equal
  have s := properEquiv neg (integralChange L)
  have hchange := (conjugacyIff (reducedMatrix q) (reducedMatrix r) s.1).mp s.2
  rw [associated_exact,associated_exact] at hchange
  have hred : reduced (discriminant p m) (EllipticGaussReduction.changeForm q.1 s.1) :=
    hchange.symm ▸ membership.mp r.2
  exact Subtype.ext ((unique s.1 (membership.mp q.2) hred).symm.trans hchange)

theorem weight_le {p m : ℕ} [Fact p.Prime] (neg : discriminant p m<0)
    (D : PrimeToPQuotientData p m) (q : Forms p m) :
    (EllipticReducedKronecker.weight q.1:ℝ)≤FastEllipticWeightedSource.weight (D.realised q) := by
  let localAut (f : FastEllipticShortOrbits.Auto (D.realised q)) :=
    (stabilizers (reducedMatrix q)) (properEquiv neg (integralChange (D.automorphism q f)))
  have inj : Function.Injective localAut := by
    intro f g same
    apply D.faithful q
    have e := (properEquiv neg).injective ((stabilizers (reducedMatrix q)).injective same)
    exact (integral_exact _).symm.trans ((congrArg (fun u => rational u.1) e).trans (integral_exact _))
  have ar := membership.mp q.2
  let e : Auto (associated (reducedMatrix q).1) ≃ Auto q.1 := by rw [associated_exact]
  letI : Finite (Auto q.1) := Finite.of_injective _ (properColumns ar).injective
  have card := Nat.card_le_card_of_injective (e ∘ localAut) (e.injective.comp inj)
  letI : Nonempty (FastEllipticShortOrbits.Auto (D.realised q)) := ⟨1⟩
  have sourcePos : 0 < Nat.card (FastEllipticShortOrbits.Auto (D.realised q)) := Nat.card_pos
  rw [exactWeights ar,FastEllipticWeightedSource.weight]
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  exact one_div_le_one_div_of_le (by exact_mod_cast sourcePos) (by exact_mod_cast card)

theorem fixed {p m : ℕ} [Fact p.Prime] (neg : discriminant p m<0)
    (D : PrimeToPQuotientData p m) : (H (discriminant p m):ℝ)≤classMass p m := by
  unfold classMass
  change _ ≤ ∑ c : Curves p m,FastEllipticWeightedSource.weight c
  have hH : (H (discriminant p m):ℝ)=∑ q : Forms p m,(EllipticReducedKronecker.weight q.1:ℝ) := by
    rw [H,Rat.cast_sum]
    exact (sum_attach _ (fun q : Form => (EllipticReducedKronecker.weight q:ℝ))).symm
  rw [hH]
  calc
    _ ≤ ∑ q : Forms p m,FastEllipticWeightedSource.weight (D.realised q) :=
      sum_le_sum (fun q _ => weight_le neg D q)
    _ = ∑ c ∈ (univ : Finset (Forms p m)).image D.realised,
          FastEllipticWeightedSource.weight c :=
      (sum_image (fun _ _ _ _ equal=>realised_injective neg D equal)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => by
      unfold FastEllipticWeightedSource.weight
      positivity)

theorem oneSided (realization : LocalRealization) : OrdinaryMassLower := by
  intro p hp p3 m mid ord
  obtain ⟨D⟩ := realization p p3 m mid ord
  exact fixed (discrRange hp.out.pos mid).2.1 D

theorem fromDeuring (deuring : OrdinaryDeuring) : OrdinaryMassLower := by
  intro p _ p3 m mid ord
  exact le_of_eq (deuring p p3 m mid ord).symm

end EllipticOrdinaryLocalMass
set_option linter.hashCommand false in
#print axioms EllipticOrdinaryLocalMass.oneSided
