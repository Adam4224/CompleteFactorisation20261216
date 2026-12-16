module

public import BitYFlagReportLimit
import all BitPublicPivotCursor

@[expose] public section

/-! Uniformly bounded report inputs on visits. The child allowance
is applied exactly according to the outcome of the report stage. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitYFlagTrial (width once_width ReachedVisits)
open FifthIncoming (fieldPrimes offsets)
open BitYFlagPublic (Visit)
open BitYFlagPhysical (auxPrice)
open BitPublicPivotCursor (draws auxSlot)
open private actualSupport from BitPublicPivotCursor
variable {C : Context} {R : Frame} {m : Mode} {child : Child C.N} {u g : T}
  {W K L H N : ℕ}

open BitYPublic.Transaction (Bound reports)
open BitPrivatePointInput (rawTest)
noncomputable def BoundedKernel (k : ℕ) (C : Context) (L : ℕ) :=
  ∀ R ∈ C.S.first :: C.S.tail, ∀ t, RFrame R t →
    ∀ (m : Mode), 0 < m.prime → m.prime ≤ R.parent → ∀ u (h : RMode m u),
    ∀ (child : Child C.N) g H, ChildCalls True child g H → Mounted.Present C R child →
    ∀ bits ρ xs rank tail, (read (strip C R m) xs).2=some (rank,tail) →
      let a := args C R m child rank.val u g h
      let e := resumeEnv C R m rank.val u g (.pair (input C t u g bits) ρ)
      ∀ v, a.out.1=some v → rawTest v = true →
        ReportReady a v tail (reportSpan k C.N) →
        Bound reports (a.context e v) tail (a.stage v tail) (L+billedCandidate (a.stage v tail).2*((C.N.size+1)*H))

noncomputable def BoundedReports (v : Visit k N) (F : T) (L : ℕ) :=
  letI := v.nz
  let xs := draws v.D
  let M := auxPrice N v.n v.m
  ∀ t (ht : RSchedule (mount k N) t) (i : Fin xs.length) a j,
    Call F (num i.val) a j → j≤M → ∀ ha : Fields.RField (v.m+2) (v.forms i) a,
    (∀ l : Fin (v.m+2+1), Call a (num l.val) (integer (v.forms i l)) M) →
    BoundedKernel k ⟨v.rh,v.grh,0,0,N,mount k N,(xs.get i).1,(xs.get i).2.1,
      v.m+2,v.forms i,(v.a (auxSlot v.D i)).bad,t,a,ht,ha⟩ L


variable {X : ℕ→Type}

theorem bounded_kernel (same : C.S=mount k C.N) (fee : C.fee=0) (tick : C.tick=0)
    (hq : C.Q∈fieldPrimes C.S.height) (hr : C.r∈offsets C.S.height)
    (heights : (mount k C.N).height≤C.N ∧ (mount k C.N).base≤C.N ∧
      ∀ x : BitYPivot.Level k C.N,x.val.width≤C.N ∧ x.val.child≤C.N ∧
        x.val.parent.size≤BitYSparse.auxBits k C.N)
    (degree : C.n ≤ C.N.size)
    (coef : ∀ l : Fin (C.n+1), Call C.v (num l.val) (integer (C.F l)) K)
    (field : ∀ l, (C.F l).natAbs.size ≤ C.N.size)
    (body : BoundedKernel k C L) :
    ReportKernel C L := by
  intro R mem t rt m hp le u hu child g H hc present bits ρ xs rank tail hit a e vec got ok
  have member : R∈BitYPivot.levels k C.N := by rw [BitYPivot.levels,←same]; exact mem
  let W := Go.width k C.N
  have p : m.prime.size≤W :=
    ((Nat.size_le_size le).trans (heights.2.2 ⟨R,member⟩).2.2).trans (Nat.le_add_left _ _)
  have v : R.width.size≤W :=
    (Nat.size_le_size (heights.2.2 ⟨R,member⟩).1).trans (Nat.le_add_right _ _)
  have h : C.S.height.size≤W := by
    rw [same]
    exact (Nat.size_le_size heights.1).trans (Nat.le_add_right _ _)
  let s := strip C R m
  have q := (BitYFlagPhysical.ranges hq hr).1.trans h
  have r := (BitYFlagPhysical.ranges hq hr).2.trans h
  have d : digits s ≤ 2*W :=
    (BitAuxiliaryPaidTrial.count_digits m _ _ _ _ hp hq hr).trans (Nat.mul_le_mul_left 2 v)
  have hsize : Floor.Strip.size s ≤ 6*W := by
    have z := (BitYPre.residue_width hp (LateAuxiliaryFloorRank.residue C.Q C.r m)).trans p
    dsimp only [s,Floor.Strip.size,strip]
    omega
  have z := once_width C same fee tick hq hr mem hp le present xs
  have rankBound : rank.val.size ≤ digits s := Nat.size_le.mpr rank.isLt
  have eq := once_eq C R m child u g hu xs
  dsimp only at eq
  rw [hit] at eq
  rw [eq] at z
  change ((count s).2+((read s xs).1+(a.answer tail).1)).size≤width k C.N at z
  have total := (Nat.size_le_size (Nat.le_add_left _ _)).trans z
  have cc := (Nat.size_le_size (Nat.le_add_left _ _)).trans total
  have window : Floor.Strip.size a.s+a.rank.size+a.fee.size+a.N.size+
      (a.answer tail).1.size≤reportSpan k C.N := by
    change Floor.Strip.size s+rank.val.size+C.fee.size+C.N.size+(a.answer tail).1.size≤reportSpan k C.N
    rw [fee]
    dsimp only [W,reportSpan] at *
    omega
  have base : C.S.base≤C.N := by rw [same]; exact heights.2.1
  have n : C.N.size≤reportSpan k C.N := by unfold reportSpan; omega
  have ready := argument_room a vec tail got ok base (heights.2.2 ⟨R,member⟩).2.1 fee
    (show m.prime.size≤reportSpan k C.N by dsimp only [W,reportSpan] at *; omega)
    (degree.trans n) coef (fun i => (field i).trans n) window
  have calls := body R mem t rt m hp le u hu child g H hc present bits ρ xs rank tail hit vec got ok ready
  have eq : a.visits H tail = billedCandidate (a.stage vec tail).2*((C.N.size+1)*H) := by
    unfold Transaction.Request.visits
    rw [ready.2.2.2.2.2.2]
    rfl
  refine (calls.mono ?_)
  rw [eq]

theorem to_reports (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (v : Visit k N) (F : T) (L : ℕ), BoundedReports v F L →
      Reports v F L := by
  filter_upwards [BitYPivot.parameters late,BitYSparse.geometry_data late] with N schedule geom
  intro v F L point
  let _ := v.nz
  intro t ht i a j call le ha coef
  have h := point t ht i a j call le ha coef
  have support : ((draws v.D).get i).1∈FifthIncoming.fieldPrimes (mount k N).height ∧
      ((draws v.D).get i).2.1∈FifthIncoming.offsets (mount k N).height := by
    rw [BitAuxiliaryNumberSchedule.mount_value (NeZero.pos N)]
    exact actualSupport v.D i
  obtain ⟨dh,c⟩ := geom _ _ v.dn v.dm v.D (auxSlot v.D i)
  change 2*(v.m+2)≤N.size at dh
  have co (l : Fin (v.m+2+1)) : (v.forms i l).natAbs.size≤N.size := by
    rw [v.same i]
    exact Nat.size_le_size (c l)
  exact bounded_kernel (k:=k) (C:=⟨v.rh,v.grh,0,0,N,mount k N,((draws v.D).get i).1,((draws v.D).get i).2.1,
    v.m+2,v.forms i,(v.a (auxSlot v.D i)).bad,t,a,ht,ha⟩) rfl rfl rfl support.1 support.2 schedule (by change v.m+2≤N.size; omega)
    coef co h

theorem bounded_reached (late : 15≤k) (v : ∀ N,X N→Visit k N) (g : ∀ N,X N→T)
    (point : ∃ L : Cost X, Rate 0 L ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
      BoundedReports (v N x) (g N x) (L N x)) :
    ∃ o : Cost X, Rate 0 o ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,BitYFlagTrial.ReachedRequired
      YPrograms.code.BitAuxiliaryPaidTrial.trial (v N x) (g N x) (o N x) := by
  apply report_reached late v g
  obtain ⟨L,l,point⟩ := point
  refine ⟨L,l,?_⟩
  filter_upwards [to_reports late,point] with N e h
  exact fun x=>e _ _ _ (h x)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.bounded_reached
