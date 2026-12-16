module

public import BitTapeTrialHeader
public import BitAuxiliaryTrialCursor
public import BitTapeGenusWord

@[expose] public section

/-! The public mode tests exact divisibility before reducing either
argument. Decode a strip once, then submit the corrected coordinates
to the same gate used by the private source. -/
noncomputable section
namespace BitTape.Trial.Auxiliary
open BitXCode (T num integer)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Point (Params Task)
open BitYSource
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report)
open TreeIO (state width)
open LateInternalGatePrices (genus)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 70000
variable {N M d : ℕ} {r : Request N} {l : Bool} {ctx : T}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool}

open BitPrivatePointInput (acceptTest rawTest)
open BitPrivateChildrenInput (childList)
open BitTape.Private.Log (atomTree)
open Point (proper parent)
open BitYFlagAccept (measured limit)
open BitYSparse (FactorRoom)
open BitYPrivate (listTree)
open BitYPublic.Floor.Rank (encode)
variable {s : Task N} {rat alg : Report}

open Point (reportFactor native_bound scale_pos)
open ScreenReport (All)
open BitYSource.Frame (expense)
variable {P : Draw.Block Pair.Port}

open BitYPublic.Floor.Rank (decoded rep chosen)
open BitYPublic.Transaction (raw rawCharge)
open BitYSource.Rank (Job)
open BitYSource.Rank.Request (maxJob)
variable {i : ℕ} {entry : T}

open BitYPublic.Transaction (along)
open BitYProbeCount (fstFast)
open AuxiliaryExecutedFrame (Mode)
open BitPrivateBudgetedRank (Strip)
open LateAuxiliaryFloorRank (residue)
open BitPrivateRankInput (rankThen)
open FifthRecursiveSourceTransaction (Result)
open BitAuxiliaryTrialCursor (trialNumbers)

noncomputable def divide (n q : ℕ) := if q∣n then n/q else 0

theorem div_fast {S : Type} {e : S→T} {w n q : S→ℕ} (x : Num e w n) (y : Num e w q) :
    Num e w (fun s=>divide (n s) (q s)) := by
  apply (x.branch ((x.div y).mul y) (x.div y) (.const 0)).eq
  intro s
  unfold divide
  have h : n s ≤ n s / q s * q s ↔ q s ∣ n s := by
    constructor
    · intro le
      rw [le_antisymm le (Nat.div_mul_le_self _ _)]
      exact dvd_mul_left _ _
    · intro h;exact (Nat.div_mul_cancel h).ge
  simp only [h]

noncomputable def left (l : Bool) (j : Job) :=
  divide (j.p.r*j.v.2-j.p.Q*j.v.1) (if l then 1 else j.p.q)
noncomputable def right (l : Bool) (j : Job) :=
  divide (BitPrivateInternalInput.norm j.F j.v) (if l then j.p.q else 1)

theorem args (l : Bool) : Num Job.args Job.bound (left l) ∧ Num Job.args Job.bound (right l) := by
  have q : Num Job.args Job.bound (fun j=>j.p.q) :=
    ⟨along BitYPublic.Floor.Rank.arg_q.width Job.p Job.p_small,Job.init.left.left⟩
  have a : Num Job.args Job.bound (fun j=>j.p.r*j.v.2-j.p.Q*j.v.1) := (Job.argument true).1
  cases l
  · exact ⟨div_fast a q,div_fast Job.magnitude (.const 1)⟩
  · exact ⟨div_fast a (.const 1),div_fast Job.magnitude q⟩

noncomputable def localOut (l : Bool) (j : Job) := T.pair (rep (decoded j.p)).left
  (.pair (encode j.v) (.pair (num (left l j)) (num (right l j))))

theorem fast (l : Bool) : Fast Job.args Job.bound (localOut l) :=
  (fstFast Job.decoded_fast).pair ((Job.coords.1.fast.pair Job.coords.2.fast).pair
    ((args l).1.fast.pair (args l).2.fast))

noncomputable def core (l : Bool) := BitYSeed.body (fast l)
noncomputable def power (l : Bool) := BitYSeed.exp (fast l)

theorem core_run (l : Bool) (j : Job) (c : T) :
    Within (core l) (.pair (Job.args j) c) (localOut l j) ((Job.bound j+2)^power l) :=
  BitYSeed.priced (fast l) j c

noncomputable def task (r : Request N) (l : Bool) (i : ℕ) : Task N :=
  let j := r.job i
  ⟨r.params,j.v,left l j,right l j⟩

theorem combined (l : Bool) : Small Job.bound
    (fun j=>j.v.1.size+j.v.2.size+(left l j).size+(right l j).size) :=
  (Job.v_small.add (args l).1.width).add (args l).2.width

noncomputable def pointCap (l : Bool) (U : ℕ) := U+(maxJob U+2)^Classical.choose (combined l)

theorem point_width (r : Request N) (l : Bool) (h : r.sized M) (k : ℕ) (hk : k.size≤Rank.width r.s) :
    Point.Width (task r l k) (pointCap l M) := by
  have b := (Classical.choose_spec (combined l) (r.job k)).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (r.job_bound h _ hk) 2) _)
  dsimp only at b
  have z := h.2
  refine ⟨?_,z.1.trans (Nat.le_add_right _ _),z.2.1.trans (Nat.le_add_right _ _),
    z.2.2.trans (Nat.le_add_right _ _),?_,?_⟩
  · change (r.job k).v.1.size+(r.job k).v.2.size ≤ _
    unfold pointCap; omega
  · change (left l (r.job k)).size ≤ _
    unfold pointCap;omega
  · change (right l (r.job k)).size ≤ _
    unfold pointCap;omega

noncomputable def inside : Mode → Bool
  | .source _ => false
  | .internal .. => true

noncomputable def Fits (r : Request N) (m : Mode) : Prop :=
  r.s.q=m.prime ∧ r.s.slope=(residue r.s.Q r.s.r m).val ∧
  r.params.p=m.prime ∧ r.params.fast=false ∧ r.params.live=true ∧
  r.params.base=r.params.y ∧ r.params.room=N.size+1 ∧
  PhysicalStripFibres.low r.s.M r.s.V ≤ PhysicalStripFibres.high r.s.M r.s.V

theorem arguments {m : Mode} (f : Fits r m) (i : ℕ) :
    (task r (inside m) i).a=AuxiliaryExecutedArguments.rational m.tag r.s.Q r.s.r (r.job i).v ∧
    (task r (inside m) i).b=AuxiliaryExecutedArguments.algebraic m.parent r.F (r.job i).v := by
  have q : (r.job i).p.q=m.prime := f.1
  cases m <;> simp only [task,left,right,inside,Bool.false_eq_true,ite_true,ite_false,
    AuxiliaryExecutedArguments.rational,AuxiliaryExecutedArguments.algebraic,divide,q,
    BitPrivateInternalInput.norm_eq] <;> exact ⟨rfl,rfl⟩

theorem kids (child : ℕ → Input (Outcome N Word)) (m : ℕ) (qs : List ℕ) :
    BitPrivateChildrenInput.children child m qs=BitAuxiliaryTrialCursor.children child m qs := by
  induction m generalizing qs with
  | zero => cases qs <;> rfl
  | succ m ih =>
    cases qs with
    | nil => rfl
    | cons x xs =>
      rw [BitPrivateChildrenInput.children,BitAuxiliaryTrialCursor.children,ih]
      rfl

theorem report (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N base y a : ℕ) :
    BitYSource.read rh grh false N base y a = BitAuxiliaryTrialCursor.rational rh grh N y a :=
  (BitPrivateReportInput.rational_eq rh grh _ (BitCantorBudgetedTrial.exact_trial rh grh) _ _ _).trans
    (BitAuxiliaryTrialCursor.rational_value rh grh _ _ _)

noncomputable def atPoint (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (r : Request N) (m : Mode) (v : ℕ×ℕ) :=
  BitAuxiliaryTrialCursor.point rh grh N m.prime r.params.y r.params.Y
    (AuxiliaryExecutedArguments.rational m.tag r.s.Q r.s.r v)
    (AuxiliaryExecutedArguments.algebraic m.parent r.F v) v
    (fun z=>BitAuxiliaryTrialCursor.children
      (fun q=>r.params.child q (FifthSourceIncidence.pointSlope q v))
      (N.size+1) (MainInternalChildLoop.ordered r.params.y r.params.bad z.factors))

theorem agree {m : Mode} (f : Fits r m) (i : ℕ) (bits : List Bool) :
    (task r (inside m) i).play rh grh false bits = atPoint rh grh r m (r.job i).v bits := by
  obtain ⟨ha,hb⟩ := arguments f i
  let s := task r (inside m) i
  obtain ⟨_,_,pos,fast,live,base,room,_⟩ := f
  have a : s.first rh grh=BitAuxiliaryTrialCursor.rational rh grh N s.y s.a := report _ _ _ _ _ _
  have b : s.second rh grh=BitAuxiliaryTrialCursor.rational rh grh N s.Y s.b := by
    have live' : s.live=true := live
    have fast' : s.fast=false := fast
    rw [Task.second,live',if_pos rfl,fast',report]
  have c : s.children=(fun z=>BitAuxiliaryTrialCursor.children
      (fun q=>r.params.child q (FifthSourceIncidence.pointSlope q (r.job i).v))
      (N.size+1) (MainInternalChildLoop.ordered r.params.y r.params.bad z.factors)) := by
    funext z
    change BitPrivateChildrenInput.children _ r.params.room
      (childList r.params.base r.params.bad z.factors)=_
    rw [BitPrivateChildrenInput.child_list,kids,base,room]
    rfl
  have pos' : s.p=m.prime := pos
  change s.play rh grh false bits=_
  rw [Task.play,a,b,c,pos']
  change s.a=_ at ha
  change s.b=_ at hb
  rw [ha,hb]
  rfl

end BitTape.Trial.Auxiliary
#print axioms BitTape.Trial.Auxiliary.agree
