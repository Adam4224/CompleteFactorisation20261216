module

public import PhysicalPrintedAuxiliaryCount
public import LateAuxiliaryRealizedMix

@[expose] public section

/-! Astra 6.2. The displayed auxiliary machine uses the identical complete
option word and exact rational/root address of the physical sampled field. -/
noncomputable section
namespace DisplayedAuxiliaryLawBridge
open Filter Real Finset FiniteExpectation OriginalFieldLaw FifthIncoming
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryOriginalMoment
open AuxiliaryDividedAnchors (exponent)
open NativeAuxiliaryAcceptedCount NativeAuxiliaryAcceptedMeasure NativeAuxiliaryAcceptedTransfer
open NativeAuxiliarySamplerLaw AuxiliaryTaggedEnergy PhysicalFiniteSampler
open AuxiliaryPrintedNativeMoments (weight)
open PhysicalAuxiliaryCountLaw (tape)
open SamplingPrimeAcceptedAux (Setup)
open PrintedAuxiliaryPrimeLaw (data)
open LateAuxiliaryPhysicalLaw (raw mark setup place)
open PhysicalAcceptedMoments (accept)
open PhysicalPointTest (Request)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 23500

variable {N : ℕ}

theorem weightNonneg (S : Setup N) :
    ∀Q∈fieldPrimes (height d N),∀t∈labels S.q (height d N) Q,0≤weight N S.base.form Q t := by
  intro Q _ t _
  exact LateAuxiliaryRealizedMix.weightNonneg (data S) Q t

theorem originalMass (S : Setup N) :
    avg S.q (height d N) (weight N S.base.form)=PhysicalRootedLaw.count (raw (data S)) (mark (data S)) (fun _=>1) := by
  have e := LateAuxiliaryPhysicalFibre.labels (data S) (fun _ _ _ _ => (1:ℝ))
  exact (by simpa only [Law.mean_const, mul_one] using! e.symm)
def machineAt [NeZero N] (S : Setup N) (p : ℕ) (o : Request (exponent S.row N))
    (mp : 0<PhysicalRootedLaw.count (raw (data S)) (mark (data S)) (fun _=>1)) :=
  machine (q:=S.q) S.jp S.row p S.base.form o S.env ((originalMass S).symm ▸ mp) (weightNonneg S)

theorem markExact (S : Setup N) {z : PhysicalRootedLaw.Tape} (hz : z∈(raw (data S)).support)
    (t : ZMod S.q) : mark (data S) z t ↔
      (S.q=1 ∨ FifthIncomingPublic.marked z.1.1 z.1.2 (S.base.form z.1.1 z.1.2) t z.2) := by
  rcases S.kind with q1|⟨pr,_⟩
  · exact ⟨fun _=>Or.inl q1,fun _=>LateAuxiliaryPhysicalLaw.unmarked (data S) q1 z t⟩
  · rw [or_iff_right pr.ne_one]
    exact LateAuxiliaryPhysicalLaw.physicalMark (data S) pr hz t

theorem fibre (S : Setup N) [NeZero N] (p : ℕ) (o : Request (exponent S.row N))
    (mp : 0<PhysicalRootedLaw.count (raw (data S)) (mark (data S)) (fun _=>1))
    (z : Address S.q) (hz : z∈addresses S.q (height d N)) :
    let E:=machineAt S p o mp
    let C:=coeff S.n N S.jp
    let R:=FifthChildRootLaw.event (Q:=z.1) (r:=z.2.1) (S.base.form z.1 z.2.1) z.2.2
    (E.localLaw z=conditioned C (restriction (M:=height d N) S.base.form z)) ∧
    (S.q=1 → E.localLaw z=C) ∧
    (S.q.Prime → E.localLaw z=conditioned C (accepts id R)) ∧
    (onFibre E z=conditioned (E.localLaw z) (accept (N:=N) z.1 z.2.1 (S.base.form z.1 z.2.1))) := by
  intro E C R
  refine ⟨(conditionalFibre S.jp S.base.form z hz).symm,?_,?_,rfl⟩
  · intro q1
    change (if S.q=1 then C else conditioned C (accepts id R))=C
    rw [if_pos q1]
  · intro pr
    change (if S.q=1 then C else conditioned C (accepts id R))=conditioned C (accepts id R)
    rw [if_neg pr.ne_one]

/-- The rational address, marked residue and option word come from the same original sample. -/
theorem addressOfSample (S : Setup N) {z : PhysicalRootedLaw.Tape}
    (hz : z∈(raw (data S)).support) (t : ZMod S.q) (m : mark (data S) z t) :
    let a:=(place (data S) (z,t)).1
    a∈addresses S.q (height d N) ∧
      (place (data S) (z,t)).2=z.2 ∧
      (S.q.Prime → none∉z.2) := by
  intro a
  have h : z.1∈fieldPrimes (height d N) ×ˢ offsets (height d N) := (mem_sigma.mp hz).1
  obtain ⟨hQ,hr⟩ := mem_product.mp h
  refine ⟨(addresses_mem a).mpr ⟨hQ,mem_filter.mpr ⟨mem_product.mpr ⟨hr,mem_univ _⟩,m.1⟩⟩,rfl,?_⟩
  intro pr
  have e := (markExact S hz t).mp m
  exact ((e.resolve_left pr.ne_one).2).1

theorem countExact (S : Setup N) [NeZero N] (p : ℕ) (o : Request (exponent S.row N))
    (mp : 0<PhysicalRootedLaw.count (raw (data S)) (mark (data S)) (fun _=>1))
    (z : PhysicalRootedLaw.Tape×ZMod S.q) :
    let E:=machineAt S p o mp
    let w:=place (data S) z
    PhysicalPrintedAuxiliaryCount.count S p o z=
      if IsUnit (w.1.1:ZMod N) then E.Z w.1 w.2 else 0 := by
  intro E w
  have same : PhysicalPrintedAuxiliaryCount.potential S p o z=E.Z w.1 w.2 := by
    rfl
  by_cases hu : IsUnit (z.1.1.1:ZMod N)
  · calc
      PhysicalPrintedAuxiliaryCount.count S p o z=PhysicalPrintedAuxiliaryCount.potential S p o z := by
        unfold PhysicalPrintedAuxiliaryCount.count
        split
        · rfl
        · rename_i h
          exact (h hu).elim
      _=E.Z w.1 w.2 := same
      _=(if IsUnit (w.1.1:ZMod N) then E.Z w.1 w.2 else 0) := by
        split
        · rfl
        · rename_i h
          exact (h hu).elim
  · have lz : PhysicalPrintedAuxiliaryCount.count S p o z=0 := by
      unfold PhysicalPrintedAuxiliaryCount.count
      split
      · rename_i h
        exact (hu h).elim
      · rfl
    rw [lz]
    split
    · rename_i h
      exact (hu h).elim
    · rfl

theorem original (S : Setup N) [NeZero N] (p : ℕ) (o : Request (exponent S.row N))
    (mp : 0<PhysicalRootedLaw.count (raw (data S)) (mark (data S)) (fun _=>1))
    (F : Joint (q:=S.q) Word→ℝ) :
    let E:=machineAt S p o mp
    let J:=PhysicalRootedLaw.rooted (raw (data S)) (mark (data S)) mp
    (NativeAuxiliaryAcceptedTransfer.original E).mean F=J.mean (fun z=>F (place (data S) z)) := by
  intro E J
  refine (NativeAuxiliaryAcceptedTransfer.meanFormula E F).trans ?_
  rw [show avg S.q (height d N) E.w=_ from originalMass S]
  exact (LateAuxiliaryRealizedMix.meanWord (data S) mp
    (fun Q t xs=>F ⟨⟨Q,t⟩,xs⟩)).symm

theorem fractionExact (S : Setup N) [NeZero N] (p : ℕ) (o : Request (exponent S.row N))
    (mp : 0<PhysicalRootedLaw.count (raw (data S)) (mark (data S)) (fun _=>1)) :
    let T:=data S
    let E:=machineAt S p o mp
    let J:=PhysicalRootedLaw.rooted (raw T) (mark T) mp
    fraction E=J.prob (fun z=>setup T z.1) := by
  intro T E J
  change (NativeAuxiliaryAcceptedTransfer.original E).mean (fun x=>if guard E x then 1 else 0)=_
  exact original S p o mp (fun x=>if guard E x then 1 else 0)

theorem accepted (S : Setup N) [NeZero N] (p : ℕ) (o : Request (exponent S.row N))
    (mp : 0<PhysicalRootedLaw.count (raw (data S)) (mark (data S)) (fun _=>1))
    (sp : 0<S.proposal.prob S.accepts)
    (F : Joint (q:=S.q) Word→ℝ) :
    let E:=machineAt S p o mp
    let J:=PhysicalRootedLaw.rooted (raw (data S)) (mark (data S)) mp
    (law E).mean F=(conditioned J (fun z=>setup (data S) z.1)).mean (fun z=>F (place (data S) z)) := by
  intro E J
  let A := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>setup (data S) z.1
  let G := fun z=>F (place (data S) z)
  have ap : 0<J.prob A := by
    change 0<J.mean (fun z=>if A z then 1 else 0)
    have fractionJ := PhysicalRootedLaw.mean (raw (data S)) (mark (data S)) mp
      (fun z=>if A z then 1 else 0)
    rw [show J.mean (fun z=>if A z then 1 else 0)=_ from fractionJ]
    apply div_pos _ mp
    have m := LateAuxiliaryPhysicalLaw.acceptedMass (data S)
    change (0:ℝ)<(data S).proposal.prob (data S).accepts at sp
    rw [m] at sp
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr S.qp)).mp sp
  have num : (NativeAuxiliaryAcceptedTransfer.original E).mean (keep (guard E) F)=J.mean (keep A G) :=
    original S p o mp (keep (guard E) F)
  have left := conditionalIntegral (NativeAuxiliaryAcceptedTransfer.original E) (guard E) F
  have right := conditionalIntegral J A G
  change fraction E*(law E).mean F=_ at left
  rw [fractionExact S p o mp,num] at left
  exact mul_left_cancel₀ ap.ne' (left.trans right.symm)
end DisplayedAuxiliaryLawBridge
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryLawBridge.addressOfSample
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryLawBridge.originalMass
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryLawBridge.markExact
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryLawBridge.fibre
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryLawBridge.countExact
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryLawBridge.original
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryLawBridge.accepted
