module

public import BitYFlagReached
public import BitYPublicPointRate
import all BitPublicPivotCursor

@[expose] public section

/-! Cost of a trial on the installed path, reducing its timing obligation
to report execution only after the raw test accepts the decoded point. -/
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

open BitYPublic.Transaction (Bound reports frontLimit front_limit front_rate)
open BitPrivatePointInput (rawTest)

noncomputable def ReportKernel (C : Context) (L : ℕ) :=
  ∀ R ∈ C.S.first :: C.S.tail, ∀ t, RFrame R t →
    ∀ (m : Mode), 0 < m.prime → m.prime ≤ R.parent → ∀ u (h : RMode m u),
    ∀ (child : Child C.N) g H, ChildCalls True child g H → Mounted.Present C R child →
    ∀ bits ρ xs rank tail, (read (strip C R m) xs).2=some (rank,tail) →
      let a := args C R m child rank.val u g h
      let e := resumeEnv C R m rank.val u g (.pair (input C t u g bits) ρ)
      ∀ v, a.out.1=some v → rawTest v = true →
        Bound reports (a.context e v) tail (a.stage v tail) (L+a.visits H tail)

noncomputable def Reports (v : Visit k N) (F : T) (L : ℕ) :=
  letI := v.nz
  let xs := draws v.D
  let M := auxPrice N v.n v.m
  ∀ t (ht : RSchedule (mount k N) t) (i : Fin xs.length) a j,
    Call F (num i.val) a j → j≤M → ∀ ha : Fields.RField (v.m+2) (v.forms i) a,
    (∀ l : Fin (v.m+2+1), Call a (num l.val) (integer (v.forms i l)) M) →
    ReportKernel ⟨v.rh,v.grh,0,0,N,mount k N,(xs.get i).1,(xs.get i).2.1,
      v.m+2,v.forms i,(v.a (auxSlot v.D i)).bad,t,a,ht,ha⟩ L


variable {X : ℕ→Type}
def reportSpan (k N : ℕ) :=
  8*Go.width k N + Nat.size 0 + N.size + width k N

theorem reportSpan_rate (late : 15≤k) (X : ℕ→Type) :
    Rate 0 (fun N (_ : X N)=>reportSpan k N) := by
  have c := Rate.c (X:=X)
  have s := Rate.bits (X:=X)
  have w : Rate 0 (fun N (_ : X N)=>Go.width k N) :=
    s.add (Rate.small (BitYPivot.aux_small k))
  have z := BitYFlagTrial.width_rate late X
  exact ((((c 8).left w).add (c (Nat.size 0))).add s).add z

theorem report_kernel (same : C.S=mount k C.N) (fee : C.fee=0) (tick : C.tick=0)
    (hq : C.Q∈fieldPrimes C.S.height) (hr : C.r∈offsets C.S.height)
    (heights : (mount k C.N).height≤C.N ∧ (mount k C.N).base≤C.N ∧
      ∀ x : BitYPivot.Level k C.N,x.val.width≤C.N ∧ x.val.child≤C.N ∧
        x.val.parent.size≤BitYSparse.auxBits k C.N)
    (body : ReportKernel C L) :
    Kernel C (frontLimit (reportSpan k C.N) + L) := by
  intro R mem t rt m hp le u hu child g H hc present bits ρ xs rank tail hit
  let a := args C R m child rank.val u g hu
  let E := resumeEnv C R m rank.val u g (.pair (input C t u g bits) ρ)
  refine a.point (ρ:=E) (bits:=tail)
    (body R mem t rt m hp le u hu child g H hc present bits ρ xs rank tail hit) ?_
  intro vec got
  apply front_limit a tail vec got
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
  change Floor.Strip.size s+rank.val.size+C.fee.size+C.N.size+(a.answer tail).1.size≤reportSpan k C.N
  rw [fee]
  dsimp only [W,reportSpan] at *
  omega

theorem to_points (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (v : Visit k N) (F : T) (L : ℕ), Reports v F L →
      Points v F (frontLimit (reportSpan k N)+L) := by
  filter_upwards [BitYPivot.parameters late] with N schedule
  intro v F L point
  let _ := v.nz
  intro t ht i a j call le ha coef
  have h := point t ht i a j call le ha coef
  have support : ((draws v.D).get i).1∈FifthIncoming.fieldPrimes (mount k N).height ∧
      ((draws v.D).get i).2.1∈FifthIncoming.offsets (mount k N).height := by
    rw [BitAuxiliaryNumberSchedule.mount_value (NeZero.pos N)]
    exact actualSupport v.D i
  exact report_kernel (k:=k) (C:=⟨v.rh,v.grh,0,0,N,mount k N,((draws v.D).get i).1,((draws v.D).get i).2.1,
    v.m+2,v.forms i,(v.a (auxSlot v.D i)).bad,t,a,ht,ha⟩) rfl rfl rfl support.1 support.2 schedule h

theorem report_reached (late : 15≤k) (v : ∀ N,X N→Visit k N) (g : ∀ N,X N→T)
    (point : ∃ L : Cost X, Rate 0 L ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
      Reports (v N x) (g N x) (L N x)) :
    ∃ o : Cost X, Rate 0 o ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,BitYFlagTrial.ReachedRequired
      YPrograms.code.BitAuxiliaryPaidTrial.trial (v N x) (g N x) (o N x) := by
  apply reached late v g
  obtain ⟨L,l,point⟩ := point
  refine ⟨_,(front_rate (reportSpan_rate late X)).add l,?_⟩
  filter_upwards [to_points late,point] with N e h
  exact fun x=>e _ _ _ (h x)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.report_reached
