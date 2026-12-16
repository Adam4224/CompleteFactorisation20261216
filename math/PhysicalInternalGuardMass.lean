module

public import PhysicalMarkedGuardMeasure
public import PhysicalRationalNonunit
public import MainCommonPrintedBase

@[expose] public section

/-! Astra 6.2. The setup rejection debit under the unconditioned
rational-and-coefficient root marks, uniformly through the main tree. -/
noncomputable section
namespace PhysicalInternalGuardMass
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open OriginalFieldLaw PhysicalAcceptedMoments PhysicalFiniteSampler OriginalSignedRootTape
open FifthIncomingPublic (originalSampler markedMean)
open MainPrivateGenusLimit (Rough)
open MainInternalRational OriginalMainCalibration
open scoped Classical BigOperators Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem split {d q : ℕ} [NeZero q] (u : FifthWindowCase.Sampler) (M : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form d) (ack : ℕ→ℕ→List (Option ℤ)→Prop) :
    let ν:=markedMean u M f (q:=q)
    ν (fun Q r _ xs=>if ack Q r xs then 1 else 0)+
      ν (fun Q r _ xs=>if ack Q r xs then 0 else 1)=ν (fun _ _ _ _=>1) := by
  intro ν
  rw [←FifthIncomingPublic.addOnMarks]
  congr 1
  funext Q r _s xs
  by_cases h : ack Q r xs <;> simp [h]

theorem original (rh : RiemannHypothesis) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀n q : ℕ,(dn : n+2=mainDegree N) → (pr : q.Prime) → 2<q → q≤childY N →
    ∀{F : Polynomial (ZMod 2)} (mon : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime:=⟨pr⟩
    let A:=MainCommonPrintedBase.internal dn mon irr fd base
    let f:=OriginalMainLocalCount.fieldForm A
    let ack:=fun Q r=>accept (N:=N) Q r (base.form Q r)
    let ν:=markedMean (originalSampler N large sp) (M N) f (q:=q)
    let lost:=ν (fun Q r _ xs=>if ack Q r xs then 0 else 1)
    let saved:=ν (fun Q r _ xs=>if ack Q r xs then 1 else 0)
    lost≤6*exp (-(K*H N)) ∧ ν (fun _ _ _ _=>1)-saved=lost := by
  filter_upwards [PhysicalRationalNonunit.original rh K kp,PhysicalCrtGuardTransfer.main (ι:=Unit) K kp,
    OriginalMainNearTape.transfer,FifthIncomingPooledBudget.parentDenominatorLower rh] with N nonunit guard tape env
  intro nz odd rough n q dn pr q2 qY F mon irr fd base large sp A f ack ν lost saved
  letI : Fact q.Prime:=⟨pr⟩
  let δ:=exp (-(K*H N))
  have result:=PhysicalMarkedGuardMeasure.smallLoss large sp f ack δ (exp_pos _).le env.2.2.1
    (fun Q=>IsUnit (Q:ZMod N)) nonunit (q:=q) (fun Q hQ r hr s hs=>by
      let g:=FifthChildRootLaw.system (base.form Q r) s q2 hs
      have aform : f Q r=base.form Q r:=MainCommonPrintedBase.same dn mon irr fd base hQ hr
      have sys : g.event=FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s:=by
        rw [aform];exact FifthChildRootLaw.systemEvent _ _ _ _
      have ic : g.index≤PhysicalRootIndexRoom.cap N:=by
        rw [(FifthChildRootLaw.systemSize _ s q2 hs).2]
        have cy : 0<childY N:=Nat.pow_pos (by decide)
        have cu : 0<FifthChildAlgebra.cutoff N:=Nat.pow_pos (by decide)
        have sq : childY N≤(childY N)^2:=by simpa only [pow_one] using (Nat.pow_le_pow_right cy (show 1≤2 by decide))
        exact qY.trans (sq.trans (Nat.le_mul_of_pos_right _ cu))
      refine ⟨(tape n q Q r dn q2 qY (f Q r) s hs (fun _=>0) (by simp)).2.1,?_⟩
      intro unit
      dsimp only
      rw [←sys]
      exact guard odd rough dn base hQ hr unit g (fun _=>(by decide : 0<1)) ic sp _)
  exact ⟨result,by have h:=split (q:=q) (originalSampler N large sp) (M N) f ack;change saved+lost=ν (fun _ _ _ _=>1) at h;linarith only [h]⟩

end PhysicalInternalGuardMass
#print axioms PhysicalInternalGuardMass.original
