module

public import LateAuxiliaryPhysicalPrimeMoments

@[expose] public section

/-! Astra 6.2. The normalized physical law has the exact label
disintegration used by the late auxiliary scalar and pair counts. -/
noncomputable section
namespace LateAuxiliaryPhysicalFibre

open Finset Real FiniteExpectation OriginalFieldLaw FifthIncoming
open LateAuxiliaryPhysicalLaw NativeAuxiliaryAcceptedCount
open NativeAuxiliaryAcceptedMeasure NativeAuxiliarySamplerLaw
open PhysicalAuxiliaryCountLaw AuxiliaryTaggedEnergy AuxiliaryOriginalMoment
open AuxiliaryPrintedNativeMoments (weight)
open scoped Classical BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000

variable {N : ℕ} (S : LateAuxiliaryRationalTape.Setup N)

theorem labels (F : ℕ→ℕ→ZMod S.q→Word→ℝ) :
    PhysicalRootedLaw.count (raw S) (mark S) (fun z=>F z.1.1.1 z.1.1.2 z.2 z.1.2)=
      avg S.q S.height (fun Q t=>weight N S.f Q t*
        (tape (Q:=Q) (r:=t.1) N S.jp (S.f Q t.1) t.2).mean (F Q t.1 t.2)) := by
  let q:=S.q
  let M:=S.height
  let C:=coeff S.n N S.jp
  let G:=fun z : Joint (q:=q) Word=>F z.1.1 z.1.2.1 z.1.2.2 z.2
  let H:=fun z : Address q=>weight N S.f z.1 z.2*
    (tape (Q:=z.1) (r:=z.2.1) N S.jp (S.f z.1 z.2.1) z.2.2).mean (F z.1 z.2.1 z.2.2)
  have qp : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr S.qp.ne'
  have rawEq := integral S G
  apply (div_left_inj' qp).mp
  change PhysicalRootedLaw.count (raw S) (mark S) (fun z=>G (place S z))/q=_
  rw [←rawEq]
  unfold LateAuxiliaryRationalTape.Setup.proposal
  rw [OriginalFieldLaw.jointMean]
  have eq (z : Address q) :
      C.mean (fun xs=>keep S.markedOnly G ⟨z,xs⟩)=
        (if z∈addresses q M then H z else 0)/q := by
    let A:=restriction (M:=M) S.f z
    let V:=fun xs=>G ⟨z,xs⟩
    have integ := conditionalIntegral C A V
    change C.mean (keep A V)=_
    rw [←integ]
    by_cases mem : z∈addresses q M
    · rw [if_pos mem,show A=rootTest S.f z from by
        funext xs
        simp only [A,restriction,mem,true_and],conditionedRoot]
      have root := probRoot S.jp S.f z
      have div : C.prob (rootTest S.f z)=weight N S.f z.1 z.2/q :=
        (eq_div_iff qp).mpr ((mul_comm _ _).trans root)
      rw [div]
      dsimp only [H,V,G]
      rw [div_mul_eq_mul_div]
    · have u : A=fun _=>False := by funext xs; simp only [A,restriction,mem,false_and]
      rw [u,if_neg mem,zero_div]
      simp only [Law.prob,if_false,Law.mean_const,zero_mul]
  erw [funext eq]
  rw [uniformMean]
  simp only [←Finset.sum_div]
  have choose : (∑z∈rawAddresses q M,if z∈addresses q M then H z else 0)=∑z∈addresses q M,H z := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr eligibleSubset]
  erw [choose,addresses_sum]
  unfold avg
  rw [div_right_comm]

theorem completed (mp : 0<PhysicalRootedLaw.count (raw S) (mark S) (fun _=>1))
    (F : ℕ→ℕ→ZMod S.q→Option (Fin (S.n+2)→ℤ)→ℝ)
    (mass : ∀Q∈fieldPrimes S.height,∀t∈AuxiliaryTaggedEnergy.labels S.q S.height Q,
      0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=t.1) N (S.f Q t.1) t.2) :
    (PhysicalRootedLaw.rooted (raw S) (mark S) mp).mean
      (fun z=>F z.1.1.1 z.1.1.2 z.2 (PhysicalAuxiliaryCountLaw.completed z.1.2))=
      avg S.q S.height (fun Q t=>weight N S.f Q t*
        AuxiliaryCompletedLaw.expectation (Q:=Q) (r:=t.1) N (S.f Q t.1) t.2 (F Q t.1 t.2))/
        avg S.q S.height (weight N S.f) := by
  rw [PhysicalRootedLaw.mean,labels S (fun Q r a xs=>F Q r a (PhysicalAuxiliaryCountLaw.completed xs)),
    labels S (fun _ _ _ _=>1)]
  have e : avg S.q S.height
      (fun Q t=>weight N S.f Q t*
        (tape (Q:=Q) (r:=t.1) N S.jp (S.f Q t.1) t.2).mean
          (fun xs=>F Q t.1 t.2 (PhysicalAuxiliaryCountLaw.completed xs)))=
      avg S.q S.height (fun Q t=>weight N S.f Q t*
        AuxiliaryCompletedLaw.expectation (Q:=Q) (r:=t.1) N (S.f Q t.1) t.2 (F Q t.1 t.2)) := by
    apply le_antisymm
    all_goals
      apply avgMono
      intro Q hQ t ht
      rw [PhysicalAuxiliaryCountLaw.integrate N S.jp _ _ (mass Q hQ t ht)]
  rw [e]
  simp only [Law.mean_const,mul_one]

theorem unmarkedAccepted (q1 : S.q=1)
    (mp : 0<PhysicalRootedLaw.count (raw S) (mark S) (fun _=>1))
    (ap : 0<S.proposal.prob S.accepts)
    (F : PhysicalRootedLaw.Tape→ℝ) :
    (conditioned (PhysicalRootedLaw.rooted (raw S) (mark S) mp) (fun z=>setup S z.1)).mean
      (fun z=>F z.1)=(conditioned (raw S) (setup S)).mean F := by
  let C := PhysicalRootedLaw.count (raw S) (mark S)
  have a : 0<C (fun z=>if setup S z.1 then 1 else 0) :=
    (div_pos_iff_of_pos_right (Nat.cast_pos.mpr S.qp)).mp ((acceptedMass S) ▸ ap)
  rw [PhysicalRootedLaw.accepted _ _ _ _ a]
  change (PhysicalRootedLaw.count (raw S) (mark S) (fun z=>if setup S z.1 then F z.1 else 0))/
      (PhysicalRootedLaw.count (raw S) (mark S) (fun z=>if setup S z.1 then 1 else 0))=_
  rw [unmarkedCount S q1 (fun z=>if setup S z then F z else 0),
    unmarkedCount S q1 (fun z=>if setup S z then 1 else 0)]
  change 0<PhysicalRootedLaw.count (raw S) (mark S) (fun z=>if setup S z.1 then 1 else 0) at a
  have pos : 0<(raw S).prob (setup S) := by
    change 0<(raw S).mean (fun z=>if setup S z then 1 else 0)
    rw [←unmarkedCount S q1 (fun z=>if setup S z then 1 else 0)]
    exact a
  apply (div_eq_iff pos.ne').mpr
  exact (mul_comm _ _ |>.trans (conditionalIntegral (raw S) (setup S) F)).symm

theorem primeCount (p : S.q.Prime) (F : PhysicalRootedLaw.Tape×ZMod S.q→ℝ) :
    PhysicalRootedLaw.count (raw S) (mark S) F=
      PhysicalRootedLaw.count (raw S) (PhysicalRootedLaw.mark S.f) F := by
  unfold PhysicalRootedLaw.count
  apply Law.congr
  intro z hz
  apply sum_congr rfl
  intro a _
  exact if_congr (physicalMark S p hz a) rfl rfl

end LateAuxiliaryPhysicalFibre
#print axioms LateAuxiliaryPhysicalFibre.labels
#print axioms LateAuxiliaryPhysicalFibre.completed
#print axioms LateAuxiliaryPhysicalFibre.unmarkedAccepted
