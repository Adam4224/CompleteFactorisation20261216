module

public import BitTapeTrialDecode
public import BitTapeAuxTrialCore

@[expose] public section

/-! Divisibility-checked postprocessing on the public strip.
The private and public programs use the same bit sampler. -/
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
noncomputable def afterBody (entry : T) (l : Bool) :=
  T.app (.lam inspect) (.app (.lam (core l)) (collect entry))

noncomputable def toll (l : Bool) (m : ℕ) :=
  m + (maxJob m+2)^power l + Point.guardCost (pointCap l m)+360

noncomputable def outputAt (r : Request N) (l : Bool) (i : ℕ) :=
  if got r i then payload (task r l i) else tree (.early false)

theorem inspect_run (l : Bool) (ctx : T) (r : Request N) (i : ℕ) (ρ : T) :
    Within inspect (TreeIO.frame inspect (localOut l (r.job i)) (.pair (drawn ctx r i) ρ))
      (.pair (outputAt r l i) (.bit (got r i))) (rawCharge (r.job i).v+100) := by
  let e := TreeIO.frame inspect (localOut l (r.job i)) (.pair (drawn ctx r i) ρ)
  have a : Within .arg e (localOut l (r.job i)) 2 := Within.arg
  have o : Within (.fst .outer) e (drawn ctx r i) 4 := Within.outer.left
  have h := a.left
  change Within _ _ (rep (decoded (r.job i).p)).left _ at h
  unfold rep at h
  have chk := raw (v:=(r.job i).v) a.right.left
  unfold outputAt got
  cases eq : (decoded (r.job i).p).1 with
  | none =>
    rw [eq] at h
    exact (h.no Within.literal).mono (by omega)
  | some v =>
    rw [eq] at h
    cases g : rawTest (r.job i).v <;> rw [g] at chk
    · exact (h.yes (chk.no Within.literal)).mono (by omega)
    · exact (h.yes (chk.yes ((o.right.right.right.right.mk a.right).mk Within.literal))).mono (by omega)

theorem after_run (l : Bool) (ok : Ok entry ctx r M) (hi : i.size≤Rank.width r.s) :
    Call (code (afterBody entry l)) (drawn ctx r i)
      (.pair (outputAt r l i) (.bit (got r i))) (toll l M) := by
  apply Call.body
  have j := Nat.pow_le_pow_left (Nat.add_le_add_right (r.job_bound ok.2.2.1 i hi) 2)
    (power l)
  have k : rawCharge (r.job i).v ≤ Point.guardCost (pointCap l M) :=
    Point.guard_le (point_width r l ok.2.2.1 i hi).point
  exact (Within.app .lam (Within.app .lam (collect_run ok i _) (core_run l _ _))
    (inspect_run l ctx r i _)).mono (by unfold toll;omega)


noncomputable def once (r : Request N) (m : Mode) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :=
  trialNumbers rh grh N r.s.M r.s.V r.params.y r.params.Y m r.s.Q r.s.r r.F r.params.bad r.params.child

noncomputable def after (r : Request N) (l : Bool) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (i : ℕ) (bits : List Bool) :=
  if got r i then (task r l i).play rh grh false bits else Point.declined N false bits

theorem routed {m : Mode} (f : Fits r m) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (i : ℕ) (bits : List Bool) :
    BitAuxiliaryTrialCursor.atNumbers rh grh N r.s.M r.s.V r.params.y r.params.Y m
      r.s.Q r.s.r r.F r.params.bad r.params.child i bits =
      after r (inside m) rh grh i bits := by
  have de : (decoded (r.job i).p).1 = PhysicalStripRank.decode m.prime r.s.M r.s.V r.s.Q r.s.r
      (residue r.s.Q r.s.r m).val i := by
    have h : (decoded (r.job i).p).1=PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i :=
      r.decode_eq i
    rw [h,f.1,f.2.1]
  unfold BitAuxiliaryTrialCursor.atNumbers after got
  rw [←de]
  cases eq : (decoded (r.job i).p).1 with
  | none => rfl
  | some v =>
    have hv : (r.job i).v=v := by unfold Job.v chosen;rw [eq];rfl
    subst v
    have e := agree (rh:=rh) (grh:=grh) f i bits
    refine e.symm.trans ?_
    cases g : rawTest (r.job i).v
    · change (task r (inside m) i).play rh grh false bits=Point.declined N false bits
      have a : rawTest (task r (inside m) i).v=false := g
      simp only [Task.play,BitPrivatePointInput.run,a,Bool.false_eq_true,ite_false]
      rfl
    · rfl

theorem start {m : Mode} (f : Fits r m) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    once r m rh grh = rankThen r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope
      (after r (inside m) rh grh) := by
  have fit := f.2.2.2.2.2.2.2
  have e : BitAuxiliaryTrialCursor.population m.prime r.s.M r.s.V r.s.Q r.s.r
       (residue r.s.Q r.s.r m).val =
       ReachedStripDigit.population r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope := by
    rw [BitAuxiliaryTrialCursor.population, if_pos fit, f.1,f.2.1]
  have q : BitAuxiliaryTrialCursor.atNumbers rh grh N r.s.M r.s.V r.params.y r.params.Y m
      r.s.Q r.s.r r.F r.params.bad r.params.child=after r (inside m) rh grh :=
    funext (fun i=>funext (routed f rh grh i))
  unfold once trialNumbers
  dsimp only
  rw [e,q]
  funext bits
  unfold rankThen BitPrivateRankInput.rankInput transform thenRead
  cases SmallFactorStreamedTrials.digitInput (ReachedStripDigit.population r.s.q r.s.M r.s.V
    r.s.Q r.s.r r.s.slope-1).size bits <;> rfl
noncomputable def target (l : Bool) (m : ℕ) := m+20*pointCap l m+20

theorem payload_size (l : Bool) (ok : Ok entry ctx r M) (hi : i.size≤Rank.width r.s) :
    width (payload (task r l i))≤target l M := by
  let s := task r l i
  have p : width (head s)≤M := by
    have a := ok.2.1
    change width (.pair ctx (.pair _ (.pair _ (head s)))) ≤ M at a
    simp only [TreeIO.pair_width] at a
    omega
  have hv : Point.Width s (pointCap l M) := point_width r l ok.2.2.1 i hi
  have a := Genus.width_num s.a
  have b := Genus.width_num s.b
  have u := Genus.width_num s.v.1
  have v := Genus.width_num s.v.2
  change width (payload s) ≤ _
  simp only [payload,encode,TreeIO.pair_width,target]
  rcases hv with ⟨_,_,_,_,_,_⟩
  omega

noncomputable def decodeFee (entry : T) (l : Bool) (m : ℕ) :=
  TreeIO.fee (code (afterBody entry l)) (Sample.cap m+target l m+toll l m)

theorem decode (l : Bool) (ok : Ok entry ctx r M) (hi : i.size≤Rank.width r.s) :
    (TreeIO.body (code (afterBody entry l))).Exec (state (drawn ctx r i) true)
      (state (outputAt r l i) (got r i)) (decodeFee entry l M) := by
  have a : width (drawn ctx r i)≤Sample.cap M := by
    have w := ok.2.1
    have b := hi.trans (Sample.width_le ok.2.2.1)
    have c := Genus.width_num i
    rw [drawn,TreeIO.pair_width];unfold Sample.cap;omega
  have b : width (outputAt r l i)≤target l M := by
    unfold outputAt
    split
    · exact payload_size l ok hi
    · rw [show width (tree (.early false))=3 by rfl];unfold target;omega
  exact (TreeIO.one (after_run l ok hi)).mono
    ((Nat.le_add_right _ 2).trans (((TreeIO.each _).choose_spec _ _ _ _).trans
      (Nat.pow_le_pow_left (by omega) _)))


end BitTape.Trial.Auxiliary
#print axioms BitTape.Trial.Auxiliary.decode
#print axioms BitTape.Trial.Auxiliary.start
