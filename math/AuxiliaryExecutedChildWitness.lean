module

public import AuxiliaryExecutedFrame
public import AuxiliaryPrintedFieldSupply

@[expose] public section

/-! Astra 6.2. A demanded child of an actual checked clean numerical
factor list is an admitted marked request on the identical physical tape. -/
noncomputable section
namespace AuxiliaryExecutedChildWitness
open Finset FifthIncoming FifthIncomingPublic AuxiliaryPrintedProfile
open AuxiliaryExecutedFrame AuxiliaryCleanTape
open FieldIncidences (Point norm slope)
open MainInternalChildLoop (ordered orderedEntry)
open FifthSourceIncidence (pointSlope)
open FifthPrintedGateWiring (accepts)
open MainParentChildIncidences (tapeForm)
open scoped Classical
set_option maxRecDepth 17000
set_option maxHeartbeats 4200000

theorem witnessed {N n Q r l t : ℕ} (R : Row) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : Status R N) (S : Finset Point)
    (fieldBad : ℤ) (v : Point) (fs : SmallPart.Factors)
    (q : ℕ) (entry : q∈ordered (baseCap N) fieldBad fs)
    (exactLen : xs.length=n+2) (complete : none∉xs)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (Qprime : Q.Prime) (largeQ : childCap R N<Q)
    (rough : ∀p : ℕ,p.Prime → p≤childCap R N → ¬p∣N)
    (bprime : v.2.Prime) (largeB : childCap R N<v.2)
    (clean : v∈DescendantRecurrence.clean (tapeForm Q r f xs) S (childCap R N) l t
      (AuxiliaryCleanTape.children R N) (badNat bad Q r xs))
    (factored : accepts (childCap R N) (AuxiliaryExecutedArguments.algebraic l (tapeForm Q r f xs) v) fs) :
    ∃ c : Child R N,∃ e : c.val=q,
      let s : ZMod c.val := cast (congrArg ZMod e.symm) (pointSlope q v)
      marked Q r f s xs ∧ ¬bad c Q r s xs := by
  obtain ⟨top,_required,k,her⟩ := orderedEntry entry
  obtain ⟨incoming,checked⟩ := AuxiliaryExecutedArguments.acceptedAlgebraic factored
  obtain ⟨qp,qcap,kp⟩ := checked.2.1 (q,k) her
  letI : Fact q.Prime := ⟨qp⟩
  letI : NeZero q := ⟨qp.ne_zero⟩
  have bc : v.2.Coprime q := (primeCoprime qp bprime (qcap.trans_lt largeB)).symm
  have qc : Q.Coprime q := (primeCoprime qp Qprime (qcap.trans_lt largeQ)).symm
  have divided : q∣norm (tapeForm Q r f xs) v/l := checked.2.2 ▸ MainTopChildWitness.entryDivides her kp
  have actual : q∣norm (tapeForm Q r f xs) v := divided.trans (Nat.div_dvd_of_dvd incoming)
  have root : FieldIncidences.isRoot (tapeForm Q r f xs) q (pointSlope q v).val :=
    (FieldIncidences.rootAtSlope _ v bc).mp actual
  have same : tapeForm Q r f xs=sampledForm Q r f xs := congrArg (sampledForm Q r f) done.symm
  have rootBase : FieldIncidences.isRoot (sampledForm Q r f xs) q (pointSlope q v).val :=
    same ▸ root
  have ad := completedRootAdmissible f qc (rough q qp qcap) anchor (pointSlope q v) xs exactLen rootBase
  have member : q∈AuxiliaryCleanTape.children R N := mem_filter.mpr ⟨mem_Ioc.mpr ⟨top,qcap⟩,qp⟩
  let c : Child R N := ⟨q,member⟩
  refine ⟨c,rfl,⟨ad,complete,rootBase⟩,?_⟩
  let s := pointSlope q v
  have point := (mem_filter.mp clean).2
  have atChild : FieldIncidences.atChild (tapeForm Q r f xs) l q s.val v := ⟨bc,rfl,divided⟩
  have price := point q member s.val (mem_range.mpr (ZMod.val_lt s)) atChild
  simpa only [badNat,dif_pos member,ZMod.natCast_zmod_val,c,s] using! price

end AuxiliaryExecutedChildWitness
#print axioms AuxiliaryExecutedChildWitness.witnessed
