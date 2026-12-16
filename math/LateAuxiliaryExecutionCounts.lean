module

public import LateAuxiliaryExecutedTree
public import LateAuxiliaryPhysicalQuota

@[expose] public section

/-! Astra 6.2. Literal complete-word counts and all verified demands
of the late auxiliary recursion on a single physical field. -/
noncomputable section
namespace LateAuxiliaryExecutionCounts
open Finset Filter Real FifthIncoming FifthIncomingPublic LateAuxiliarySchedule
open LateAuxiliaryExecutedTree (children child_of_le)
open LateAuxiliaryExecutedFrame
open AuxiliaryExecutedFrame (Mode)
open FieldIncidences (Point norm)
open MainInternalChildLoop (ordered orderedEntry)
open FifthSourceIncidence (pointSlope)
open FifthPrintedGateWiring (accepts)
open MainParentChildIncidences (tapeForm)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7400000

abbrev State := ∀q : ℕ,ℕ→ℕ→ZMod q→List (Option ℤ)→Prop

def phase : (m : Mode)→ZMod m.parent
  | .source _ => 0
  | .internal _ s => s

def carrier (j N Q r : ℕ) (R : Row) (m : Mode) :=
  AuxiliaryActualIncidence.carrier m.tag (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r

def clean {n : ℕ} (j N Q r : ℕ) (R : Row) (m : Mode)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (later : State) : Finset Point :=
  DescendantRecurrence.clean (tapeForm Q r f xs) (carrier j N Q r R m) (childAt j R N)
    m.parent (phase m).val (children j R N) (fun q s=>later q Q r (s:ZMod q) xs)

def nativeMean {n : ℕ} (j N Q r : ℕ) (R : Row) (m : Mode)
    (f : FieldIncidences.Form (n+2)) (jp : 0<N.size) :=
  LateAuxiliaryPhysicalQuota.mean (j:=j) (r:=R) m.tag Q r (phase m) f jp

def good {n : ℕ} (j N Q r : ℕ) (R : Row) (m : Mode)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (later : State) (jp : 0<N.size) : Prop :=
  let P:=m.rationalSet (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r
  let Z:=m.ordinarySet (tapeForm Q r f xs) (childAt j R N) (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r
  let μ:=nativeMean j N Q r R m f jp
  LateAuxiliaryDensity.reference j R N m.parent m.tag/2≤(P.card:ℝ) ∧
    μ/2≤(Z.card:ℝ) ∧ (Z.card:ℝ)≤3*μ/2 ∧ μ/4≤((clean j N Q r R m f xs later).card:ℝ)

theorem cleanSub {n : ℕ} (j N Q r : ℕ) (R : Row) (m : Mode) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (later : State) :
    clean j N Q r R m f xs later⊆
      m.ordinarySet (tapeForm Q r f xs) (childAt j R N) (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r := by
  cases m <;> exact filter_subset _ _

theorem ordinaryCount {j N Q r n : ℕ} (R : Row) (m : Mode)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (valid : m.valid (baseCut j N))
    (len : xs.length=n+2)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (root : m.parent=1 ∨ marked Q r f (phase m) xs) (alive : ¬Q∣N) :
    ((m.ordinarySet (tapeForm Q r f xs) (childAt j R N)
      (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r).card:ℝ)=
      LateAuxiliaryRealizedFloor.hitsOnWord m.tag Q r (phase m) f
        (LateAuxiliaryPhysicalQuota.ordinary j N R).ask xs := by
  unfold LateAuxiliaryRealizedFloor.hitsOnWord PhysicalAuxiliaryCountLaw.completed
  rw [if_pos done]
  change _=LateAuxiliaryCountDecomposition.hits m.tag Q r (phase m) f
    (LateAuxiliaryPhysicalQuota.ordinary j N R).ask (PhysicalFiniteSampler.decode (n+2) xs)
  unfold LateAuxiliaryCountDecomposition.hits
  rw [if_neg alive]
  rw [←LateAuxiliaryWindow.alphabetEq j R N]
  cases m with
  | source p =>
    exact AuxiliaryActualIncidence.ownCount (p:=p) f xs
  | internal q s =>
    have qp : q.Prime := valid.1
    letI : Fact q.Prime := ⟨qp⟩
    have markedAt : marked Q r f s xs := root.resolve_left qp.ne_one
    exact AuxiliaryActualIncidence.candidateCount (p:=1) f xs s markedAt len

theorem witnessed {j N n Q r : ℕ} (R : Row) (m : Mode) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (later : State) (fieldBad : ℤ) (v : Point)
    (fs : SmallPart.Factors) (q : ℕ) (entry : q∈ordered (baseCut j N) fieldBad fs)
    (len : xs.length=n+2) (complete : none∉xs)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (Qprime : Q.Prime) (largeQ : childAt j R N<Q)
    (rough : ∀p : ℕ,p.Prime → p≤childAt j R N → ¬p∣N)
    (bprime : v.2.Prime) (largeB : childAt j R N<v.2)
    (hv : v∈clean j N Q r R m f xs later)
    (factored : accepts (childAt j R N) (AuxiliaryExecutedArguments.algebraic m.parent (tapeForm Q r f xs) v) fs) :
    q∈children j R N ∧ marked Q r f (pointSlope q v) xs ∧ ¬later q Q r (pointSlope q v) xs := by
  obtain ⟨top,_required,k,her⟩ := orderedEntry entry
  obtain ⟨incoming,checked⟩ := AuxiliaryExecutedArguments.acceptedAlgebraic factored
  obtain ⟨qp,qcap,kp⟩ := checked.2.1 (q,k) her
  letI : Fact q.Prime := ⟨qp⟩
  letI : NeZero q := ⟨qp.ne_zero⟩
  have bc : v.2.Coprime q := (primeCoprime qp bprime (qcap.trans_lt largeB)).symm
  have qc : Q.Coprime q := (primeCoprime qp Qprime (qcap.trans_lt largeQ)).symm
  have divided : q∣norm (tapeForm Q r f xs) v/m.parent := checked.2.2 ▸ MainTopChildWitness.entryDivides her kp
  have actual : q∣norm (tapeForm Q r f xs) v := divided.trans (Nat.div_dvd_of_dvd incoming)
  have root : FieldIncidences.isRoot (tapeForm Q r f xs) q (pointSlope q v).val :=
    (FieldIncidences.rootAtSlope _ v bc).mp actual
  have same : tapeForm Q r f xs=sampledForm Q r f xs := congrArg (sampledForm Q r f) done.symm
  have rootBase : FieldIncidences.isRoot (sampledForm Q r f xs) q (pointSlope q v).val :=
    same ▸ root
  have ad := completedRootAdmissible f qc (rough q qp qcap) anchor (pointSlope q v) xs len rootBase
  have member : q∈children j R N := child_of_le qp top qcap
  refine ⟨member,⟨ad,complete,rootBase⟩,?_⟩
  let s := pointSlope q v
  have point := (mem_filter.mp hv).2
  have atChild : FieldIncidences.atChild (tapeForm Q r f xs) m.parent q s.val v := ⟨bc,rfl,divided⟩
  simpa only [ZMod.natCast_zmod_val,s] using point q member s.val (mem_range.mpr (ZMod.val_lt s)) atChild

end LateAuxiliaryExecutionCounts
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutionCounts.ordinaryCount
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutionCounts.witnessed
