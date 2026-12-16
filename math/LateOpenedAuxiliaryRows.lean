module

public import LateUniformOpenedProbes
public import LateAuxiliaryOpenedAtomBounds
public import LateMatrixAllowance

@[expose] public section

/-! Astra 6.2. The auxiliary half of the actual late mixed archive,
using its opened pool and unchanged physical field/probe addresses. -/
noncomputable section
namespace LateOpenedAuxiliaryRows
open Filter Finset NativeInitializedField NativeMixedLedger
open LateAuxiliarySchedule FifthIncoming FifthIncomingPublic
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (proposals fromAux AuxDraw)
open LateUniformOpenedProbes (auxiliaryDraws trip)
open LateAuxiliaryRoutedPivot (Book run)
open LateAuxiliaryRoutedCertificates (Fval)
open OriginalPhysicalSetupPool (auxRun physical)
open OriginalAuxiliaryPool (FieldDraw)
open KalaiAdaptiveTranscript
open PrivateWordProduct (Records)
open PrivatePhysicalColumns (rowColumn)
open MainInternalRequestLoop (Word)
open MainReturnedNormFactors (ValidNorm)
open FifthSignedSourceWord (correction)
open FifthRationalLedger
open MainPrivateGenusLimit (Rough)
open scoped Classical Topology
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 13500000
set_option synthInstance.maxSize 5000

section Addresses
variable {j N m s : ℕ} {jp : 0<N.size} {env : 0<envSize (fieldHeight j N)}
variable (v : Fin s→AuxDraw j N m jp env)

abbrev index (i : Fin (auxiliaryDraws v).length) : Fin s :=
  Fin.cast (List.length_ofFn) i

theorem draw_at (i : Fin (auxiliaryDraws v).length) :
    (auxiliaryDraws v).get i=trip (v (index v i)).val :=
  List.get_ofFn _ _

def bad (T : Seed N m (fieldHeight j N)) (i : Fin (auxiliaryDraws v).length) : ℤ :=
  NativeProbeParameters.bad (fromAux T jp env (v (index v i)))

abbrev RawRows := List ((ℕ×ℕ)×(Fin (auxiliaryDraws v).length×Word))

def liftRow (row : (ℕ×ℕ)×(Fin (auxiliaryDraws v).length×Word)) : (ℕ×ℕ)×(Fin s×Word) :=
  (row.1,index v row.2.1,row.2.2)

def archive {Obs Res : Type*} {raw : ℕ} (L : Log Obs Records Res raw) (rows : RawRows v) : Archive raw s :=
  ⟨L.retained,rows.map (liftRow v)⟩

end Addresses

structure Result {N raw s : ℕ} (A : Archive raw s) (F : Family N s) (Y : ℕ)
    (demand : List ℕ) (value : Fin raw→ZMod N) : Prop where
  listed : A.pivotRows.map (fun row=>row.1.1)=demand
  unique : (A.pivotRows.map (fun row=>row.1.1)).Nodup
  row : ∀i : Fin A.pivotRows.length,
    NativeMixedPrepared.Archive.RowData A F (.inr i) (A.target value (.inr i))
  high : ∀i : Fin A.pivotRows.length,
    LateMatrixAllowance.high F Y (A.record (.inr i)) (A.origin (.inr i))
  signed : ∀t∈A.pivotRows,∀q,Y<q →
    (NativePhysicalExponents.sparse (slotID (some t.2.1)) [(t.1,t.2.2)] (.prime q):ZMod 2)=if q=t.1.1 then 1 else 0
  tags : ∀t∈A.pivotRows,t.1.2=1

/-- The hypotheses name the actual returned word list. The pivot metadata
is the literal computed bad integer in its original field occurrence. -/
theorem actual {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Rough N → ∀n m s raw : ℕ,
    ∀(main : Proposal N n) (T : Seed N m (fieldHeight j N))
      (jp : 0<N.size) (env : 0<envSize (fieldHeight j N)) (v : Fin s→AuxDraw j N m jp env),
    let P:=proposals main (fun i=>fromAux T jp env (v i))
    ∀(out : LateUniformProbeFamily.Tuple P) {Obs Res : Type*} (L : Log Obs Records Res raw)
      (value : Fin raw→ZMod N) (bits : Book (j:=j) (N:=N) (auxiliaryDraws v).get L) (rows : RawRows v),
    LateAuxiliaryRoutedPool.execute (j:=j) (N:=N) T.base.form (auxiliaryDraws v) (bad v T) L bits=.row rows →
    Result (archive v L rows) (LateUniformProbeFamily.family P out) (baseCut j N)
      (LateAuxiliaryPivotQueue.demanded j N L) value := by
  filter_upwards [LateAuxiliaryOpenedAtomBounds.actual late,FifthOwnSource.prices] with N boxes prices
  intro nz rough n m s raw main T jp env v P out Obs Res L value bits rows ret
  let xs:=auxiliaryDraws v
  let A:=archive v L rows
  let F:=LateUniformProbeFamily.family P out
  have live : run (j:=j) (N:=N) xs.get T.base.form (bad v T) (List.finRange xs.length) L bits=.row rows := by
    cases e : auxRun (physical (N:=N) T.base.form) xs <;> simp only [LateAuxiliaryRoutedPool.execute,xs,e] at ret
    all_goals first | exact ret | cases ret
  have lowRough (q : ℕ) (prime : q.Prime) (bound : q≤parentAt j (first j) N) : ¬q∣N := by
    rw [LateAuxiliaryExecutedSchedule.firstCap] at bound
    exact rough q prime (bound.trans prices.2.1)
  have lead (i : Fin xs.length) (_ : i∈List.finRange xs.length) :
      (Fval xs.get T.base.form i) (Fin.last (m+2))∣bad v T i := by
    have sense : (Fval xs.get T.base.form i) = (fromAux T jp env (v (index v i))).form := by
      simp only [LateAuxiliaryRoutedCertificates.Fval,xs,draw_at,trip]
      rfl
    rw [sense]
    exact NativeSylvesterGood.lead_dvd (fromAux T jp env (v (index v i))) 1
  have «meta» := LateAuxiliaryRoutedCertificates.certificates xs.get T.base.form (bad v T) L
    (List.finRange xs.length) bits live lowRough lead (fun i=>slotID (some (index v i)))
  have listEq : A.pivotRows.map (fun row=>row.1.1)=rows.map (fun row=>row.1.1) := by
    simp only [A,archive,List.map_map]
    rfl
  have atWord (pe : ℕ×ℕ) (i : Fin s) (W : Word) (occ : (pe,i,W)∈A.pivotRows) :
      let a:=P (some i)
      pe.2=1 ∧
      (∀w∈W,IsUnit (evalAtom N a.Q a.r w) ∧ ValidNorm a.form w) ∧
      rationalValue N a.Q W*fieldValue N a.Q a.r W=1 ∧
      NativeReturnedBox.Within (LateUniformProbeFamily.width N) W ∧
      (∀w∈W,∀qe∈w.rational,qe.1.Prime ∧ ¬qe.1∣N) ∧
      (∀q : ℕ,baseCut j N<q →
        (NativePhysicalExponents.sparse (slotID (some i)) [(pe,W)] (.prime q):ZMod 2)=if q=pe.1 then 1 else 0) ∧
      LateMatrixAllowance.high F (baseCut j N) [(pe,W)] (some i) := by
    obtain ⟨e,old,eq⟩:=List.mem_map.mp occ
    obtain ⟨entry,key,word⟩:=e
    obtain ⟨rfl,rfl,rfl⟩ : entry=pe ∧ index v key=i ∧ word=W := by
      simpa only [liftRow,Prod.mk.injEq] using eq
    obtain ⟨once,_,units,product,signed,ideal⟩:=«meta».2.2 entry key word old
    obtain ⟨box,ratFacts⟩:=boxes m raw T.base.form xs (bad v T) L bits rows ret entry key word old
    have transferred : ∀w∈word,∀qe∈w.rational,qe.1.Prime ∧ ¬qe.1∣N := by
      intro w h qe g
      obtain ⟨z,_,verified⟩:=(ratFacts w h).2.2
      obtain ⟨pr,le,_⟩:=verified.2.1 qe g
      exact ⟨pr,lowRough _ pr (le.trans (LateAuxiliaryExecutedSchedule.firstCap j N).symm.le)⟩
    have coords : (xs.get key).1=(P (some (index v key))).Q ∧
        (xs.get key).2.1=(P (some (index v key))).r ∧
        Fval xs.get T.base.form key=(P (some (index v key))).form := by
      simp only [LateAuxiliaryRoutedCertificates.Fval,xs,draw_at,trip]
      exact ⟨rfl,rfl,rfl⟩
    have idBad : bad v T key=F.bad (some (index v key)) := rfl
    simp only [coords.1,coords.2.1,coords.2.2] at units product ideal
    rw [idBad] at ideal
    dsimp only
    refine ⟨once,units,product,box,transferred,?_,?_⟩
    · intro q large
      simpa only [NativePhysicalExponents.sparse,NativePhysicalExponents.entries,once,Nat.cast_one,one_mul,
        Prod.mk.eta,List.map_id',List.append_nil] using signed q large
    · intro q prime large good
      obtain ⟨slopes,norm⟩:=ideal q prime large good
      refine ⟨fun t=>?_,?_⟩
      · change rowColumn [(entry,word)] (fun W=>FifthSourcePublicRow.publicColumn (P (some (index v key))).form W q t)=0
        simp only [rowColumn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        exact mul_eq_zero_of_right _ (slopes t)
      · change rowColumn [(entry,word)] (fun W=>PhysicalArchiveHigh.normSum (P (some (index v key))).form W q)=0
        simp only [rowColumn,PhysicalArchiveHigh.normSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        exact mul_eq_zero_of_right _ norm
  refine ⟨listEq.trans «meta».1,listEq.symm ▸ «meta».2.1,?_,?_,?_,?_⟩
  · intro i
    let t := A.pivotRows.get i
    have mem : t∈A.pivotRows := List.get_mem _ i
    obtain ⟨h,units,product,box,rough',_,_⟩:=atWord t.1 t.2.1 t.2.2 mem
    refine ⟨?_,?_,?_,?_,?_⟩
    · change PrivateWordProduct.value N (P (some t.2.1)).Q (P (some t.2.1)).r [(t.1,t.2.2)]=1
      simpa only [PrivateWordProduct.value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,h,pow_one,mul_one] using product
    · intro w hw a ha
      change w∈[(t.1,t.2.2)] at hw
      obtain rfl:=List.mem_singleton.mp hw
      exact (units a ha).1
    · intro w hw a ha
      change w∈[(t.1,t.2.2)] at hw
      obtain rfl:=List.mem_singleton.mp hw
      exact (units a ha).2
    · intro w hw a ha _T q
      change w∈[(t.1,t.2.2)] at hw
      obtain rfl:=List.mem_singleton.mp hw
      exact LateUniformProbeFamily.normBelow P out (some t.2.1) q a.point (box a ha)
    · intro w hw a ha pe hp
      change w∈[(t.1,t.2.2)] at hw
      obtain rfl:=List.mem_singleton.mp hw
      exact rough' a ha pe hp
  · intro i
    let t := A.pivotRows.get i
    have mem : t∈A.pivotRows := List.get_mem _ i
    exact (atWord t.1 t.2.1 t.2.2 mem).2.2.2.2.2.2
  · intro t mem q qh
    exact (atWord t.1 t.2.1 t.2.2 mem).2.2.2.2.2.1 q qh
  · intro t mem
    exact (atWord t.1 t.2.1 t.2.2 mem).1

end LateOpenedAuxiliaryRows
set_option linter.hashCommand false in
#print axioms LateOpenedAuxiliaryRows.actual
