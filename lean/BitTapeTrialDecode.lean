module

public import BitTapeTrialGates
public import BitTapeTrialSample

@[expose] public section

/-! Rebuild the coefficient closure transiently, decode the sampled
rank, compute both norms and check the raw point before any reports. -/
noncomputable section
namespace BitTape.Trial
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
open BitYSource.Rank.Request (pointCap maxJob)
variable {i : ℕ} {entry : T}

noncomputable def drawn (ctx : T) (r : Request N) (i : ℕ) := T.pair (num i) (request ctx r)

noncomputable def collect (entry : T) :=
  let a := T.snd (.snd .arg)
  let p := a.fst
  let u := p.snd
  let v := u.snd
  let w := v.snd
  let x := w.snd
  T.mk (.mk p.fst (.mk u.fst (.mk v.fst (.mk w.fst (.mk x.fst (.mk x.snd (.fst .arg)))))))
    (.mk a.snd.fst (.app (.literal entry) (.fst (.snd .arg))))

noncomputable def inspect : T :=
  let make := T.mk (.snd (.snd (.snd (.snd (.fst .outer))))) (.snd .arg)
  let check := T.app YPrograms.code.BitPrivatePointInput.rawTest (.fst (.snd .arg))
  T.branch (.fst .arg) (stop false) (.branch check (stop false) (result make true))

noncomputable def afterBody (entry : T) (l : Bool) :=
  T.app (.lam inspect) (.app (.lam (Job.core l)) (collect entry))

noncomputable def toll (l : Bool) (m : ℕ) :=
  m + (maxJob m+2)^Job.exponent l + Point.guardCost (pointCap l m)+360

noncomputable def got (r : Request N) (i : ℕ) :=
  (decoded (r.job i).p).1.isSome && rawTest (r.job i).v

noncomputable def task (r : Request N) (l : Bool) (i : ℕ) := r.task l (r.job i).v
noncomputable def outputAt (r : Request N) (l : Bool) (i : ℕ) :=
  if got r i then payload (task r l i) else tree (.early false)

theorem collect_run (ok : Ok entry ctx r M) (i : ℕ) (ρ : T) :
    Within (collect entry) (.pair (drawn ctx r i) ρ) (r.job i).args (M+120) := by
  have a : Within .arg (.pair (drawn ctx r i) ρ) (drawn ctx r i) 2 := Within.arg
  have p := a.right.right.left
  have u := p.right
  have v := u.right
  have w := v.right
  have x := w.right
  have f := ok.1.run Within.literal a.right.left
  exact ((p.left.mk (u.left.mk (v.left.mk (w.left.mk
    (x.left.mk (x.right.mk a.left)))))).mk (a.right.right.right.left.mk f)).mono (by omega)

theorem inspect_run (l : Bool) (ctx : T) (r : Request N) (i : ℕ) (ρ : T) :
    Within inspect (TreeIO.frame inspect (Job.output l (r.job i)) (.pair (drawn ctx r i) ρ))
      (.pair (outputAt r l i) (.bit (got r i))) (rawCharge (r.job i).v+100) := by
  let e := TreeIO.frame inspect (Job.output l (r.job i)) (.pair (drawn ctx r i) ρ)
  have a : Within .arg e (Job.output l (r.job i)) 2 := Within.arg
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
    (Job.exponent l)
  have k : rawCharge (r.job i).v ≤ Point.guardCost (pointCap l M) :=
    Point.guard_le (r.point_width l ok.2.2.1 i hi).point
  exact (Within.app .lam (Within.app .lam (collect_run ok i _) (Job.core_run l _ _))
    (inspect_run l ctx r i _)).mono (by unfold toll;omega)

theorem routed (l : Bool) (r : Request N) (i : ℕ) (bits : List Bool) :
    r.after rh grh l i bits = if got r i then (task r l i).play rh grh l bits else
      Point.declined N false bits := by
  unfold Request.after got
  have de : (decoded (r.job i).p).1 = PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i := r.decode_eq i
  rw [←de]
  cases eq : (decoded (r.job i).p).1 with
  | none => rfl
  | some v =>
    have hv : (r.job i).v=v := by unfold Job.v chosen;rw [eq];rfl
    subst v
    cases g : rawTest (r.job i).v
    · change (task r l i).play rh grh l bits=Point.declined N false bits
      have a : rawTest (task r l i).v=false := g
      simp only [Task.play,BitPrivatePointInput.run,a,Bool.false_eq_true,ite_false]
      cases l <;> rfl
    · rfl

noncomputable def target (l : Bool) (m : ℕ) := m+20*pointCap l m+20

theorem payload_size (l : Bool) (ok : Ok entry ctx r M) (hi : i.size≤Rank.width r.s) :
    width (payload (task r l i))≤target l M := by
  let s := task r l i
  have p : width (head s)≤M := by
    have a := ok.2.1
    change width (.pair ctx (.pair _ (.pair _ (head s)))) ≤ M at a
    simp only [TreeIO.pair_width] at a
    omega
  have hv : Point.Width s (pointCap l M) := r.point_width l ok.2.2.1 i hi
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

end BitTape.Trial
#print axioms BitTape.Trial.decode
#print axioms BitTape.Trial.routed
