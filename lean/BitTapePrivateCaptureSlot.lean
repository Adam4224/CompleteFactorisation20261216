module

public import BitTapePrivateCaptureSlotData
public import BitTapePrivateScreensRun

@[expose] public section

noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call Within)
open MainPrivateScreenScan (Caps Counts printedOrder)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open KalaiClassLaw (Reduced)
open BitYPrivate (rowTree pairCodeTree)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


variable {k N : ℕ}

def openSlots (h : ℕ) (c : Counts) (cap : Caps) :=
  if cap.rows≤c.rows then T.pair .nil .nil
  else if h=0 then T.pair .nil .nil
  else T.pair (.pair (num k) (num N)) (.bit true)

theorem rows_check {ρ p ctx : T} {a H b n : ℕ} {I : PairCode} {cap : Caps} {c : Counts}
    (h : Within p ρ (model a ctx I cap H b c) n) :
    Within (rowsMet p) ρ (.bit (decide (cap.rows≤c.rows))) (2*n+38*min cap.rows.size c.rows.size+52) := by
  have cp : Within (pCap p).snd.snd ρ (num cap.rows) (n+6) := h.left.right.right.left.right.right
  have ct : Within (pCounts p).snd.snd.fst ρ (num c.rows) (n+9) :=
    h.left.right.right.right.right.right.right.right.left
  exact (BitYPre.le_apply cp ct).mono (by omega)

theorem class_prepare (k N : ℕ) (ctx : T) (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts)
    (key : ctx.left.right.left=num k) :
    Call classPrepare (model N ctx I cap h b c)
      (openSlots (k:=k) (N:=N) h c cap)
      (38*cap.rows.size+100) := by
  apply Call.body
  let e := TreeIO.frame classPrepareBody (model N ctx I cap h b c) .nil
  have t : Within .arg e (model N ctx I cap h b c) 2 := .arg
  have wc := min_le_left cap.rows.size c.rows.size
  have q := rows_check t
  by_cases full : cap.rows≤c.rows
  · rw [openSlots,ite_eq_left full]
    rw [decide_eq_true full] at q
    refine (q.yes (Within.literal (y:=T.pair .nil .nil))).mono ?_
    omega
  · rw [openSlots,ite_eq_right full]
    rw [decide_eq_false full] at q
    have h₀ := t.left.right.right.right.left
    cases h with
    | zero =>
      rw [BitXCode.num_zero] at h₀
      exact (q.no (h₀.no (Within.literal (y:=T.pair .nil .nil)))).mono (by omega)
    | succ h =>
      have code : Within (pK .arg) e (num k) 6 := by
        rw [←key]
        exact t.right.fst.snd.fst
      have ready := (code.mk t.left.left).mk (Within.literal (y:=T.bit true))
      exact (q.no (h₀.positive (Nat.succ_pos h) ready)).mono (by omega)

theorem class_reject (N : ℕ) (ctx : T) (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts) :
    Call classCommit (.pair (Class.returned (none : Option (Reduced N))) (model N ctx I cap h b c))
      (.pair (exhausted (model N ctx I cap h b c)) (.bit true)) 40 := by
  apply Call.body
  have t : Within .arg (TreeIO.frame classCommitBody (.pair (Class.returned (none : Option (Reduced N))) (model N ctx I cap h b c)) .nil) _ 2 := .arg
  exact ((t.left.yes (t.left.left.no (Within.mk (Within.literal (y:=T.tag 0))
    (Within.mk (Within.literal (y:=T.nil)) t.right)))).mk (Within.literal (y:=T.bit true))).mono (by decide)

def picked {N : ℕ} (s : T) (a : PrivateChronological.Slot N) :=
  match a with
  | .factor d=>discovered s d
  | .accepted r=>accept s r

theorem class_commit {N : ℕ} (installed : BitYSlotControl.Installed)
    (ctx : T) (I J : Reduced N) (cap : Caps) (h b : ℕ) (c : Counts) :
    let old := model N ctx (.ofAccepted I) cap h b c
    Call classCommit (.pair (Class.returned (some J)) old)
      (.pair (picked old (Endpoint.result I J)) (.bit true))
      (BitYSlotControl.operationFee N+200) := by
  dsimp only
  apply Call.body
  let old := model N ctx (.ofAccepted I) cap h b c
  let Y := Class.returned (some J)
  let arg := T.pair Y old
  let e := TreeIO.frame classCommitBody arg .nil
  let o := BitYSlotControl.outcome (Endpoint.result I J)
  let route : T := .branch T.arg.fst
    (stop T.outer.fst.snd (.literal (.tag 2)) T.arg.snd.fst)
    (stop T.outer.fst.snd (.literal (.tag 3)) T.arg.snd.fst)
  have t : Within .arg e arg 2 := .arg
  have x := t.right
  have r := (Endpoint.computed installed I J).run Within.literal ((x.left.left).mk
    (x.left.right.left.mk t.left.left))
  have y := r.left
  let f := TreeIO.frame route o e
  have u : Within .arg f o 2 := .arg
  have par : Within T.outer.fst.snd f old 5 := Within.outer.left.right
  cases h : Endpoint.result I J with
  | factor d =>
    have b := u.fst
    have v := u.snd.fst
    dsimp only [o] at b v
    rw [h] at b v
    have q : Within route f (discovered old d) 30 := by
      refine (b.no (Within.mk (Within.literal (y:=T.tag 2)) (v.mk par))).mono ?_
      decide
    have go := Within.app Within.lam y q
    exact ((t.left.yes (t.left.left.yes go)).mk (Within.literal (y:=T.bit true))).mono (by omega)
  | accepted row =>
    have b := u.fst
    have v := u.snd.fst
    dsimp only [o] at b v
    rw [h] at b v
    have q : Within route f (accept old row) 30 := by
      refine (b.yes (Within.mk (Within.literal (y:=T.tag 3)) (v.mk par))).mono ?_
      decide
    have go := Within.app Within.lam y q
    exact ((t.left.yes (t.left.left.yes go)).mk (Within.literal (y:=T.bit true))).mono (by omega)

theorem class_done {N : ℕ} (ctx : T) (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts) :
    Call classCommit (.pair .nil (model N ctx I cap h b c))
      (.pair (if cap.rows≤c.rows then depletedRows (model N ctx I cap h b c)
        else exhausted (model N ctx I cap h b c)) (.bit true)) (38*cap.rows.size+120) := by
  apply Call.body
  let e := TreeIO.frame classCommitBody (.pair .nil (model N ctx I cap h b c)) .nil
  have t : Within .arg e (.pair .nil (model N ctx I cap h b c)) 2 := .arg
  have q := rows_check t.right
  have wt := min_le_left cap.rows.size c.rows.size
  by_cases full : cap.rows≤c.rows
  · rw [ite_eq_left full]
    rw [decide_eq_true full] at q
    have r := Within.mk (Within.literal (y:=T.tag 1)) (Within.mk (Within.literal (y:=T.nil)) t.right)
    exact ((t.left.no (q.yes r)).mk (Within.literal (y:=T.bit true))).mono (by omega)
  · rw [ite_eq_right full]
    rw [decide_eq_false full] at q
    have r := Within.mk (Within.literal (y:=T.tag 0)) (Within.mk (Within.literal (y:=T.nil)) t.right)
    exact ((t.left.no (q.no r)).mk (Within.literal (y:=T.bit true))).mono (by omega)

end BitTape.Private.Capture.Slot

namespace BitTape.Private.Capture.Slot
open MainPrivateScreenScan (ScanResult)
open MainPrivateScreenReports (initial)
open BitXCode (T num)
open BitYCost (Within Call)

theorem screen_start {k N : ℕ} (ctx : T) (key : ctx.left.right.left=num k) (I : PrivateCanonicalProduct.PairCode)
    (cap : MainPrivateScreenScan.Caps) (h b : ℕ) (c : MainPrivateScreenScan.Counts)
    (row : PrivateChronological.Row N) (pos : 0<row.endpoint.a) :
    Call screenPrepare (accept (model N ctx I cap h b c) row)
      (.pair (Screens.live k N row.endpoint.a cap c (initial row.endpoint.a pos) MainPrivateScreenScan.printedOrder) (.bit true)) 170 := by
  apply Call.body
  let old := model N ctx I cap h b c
  let e := TreeIO.frame screenPrepareBody (accept old row) .nil
  have t : Within .arg e (accept old row) 2 := .arg
  have x := t.right.right
  have k₀ : Within (pK T.arg.snd.snd) e (num k) 8 := by rw [←key];exact x.right.fst.snd.fst
  have n := x.left.left
  have a := t.right.left.left.left
  have capO := x.left.right.right.left
  have ct := x.left.right.right.right.right.right
  have init := Within.mk (Within.literal (y:=T.nil))
    (a.mk (Within.literal (y:=BitYScreen.proofData)))
  have req := k₀.mk (n.mk (a.mk (capO.mk (ct.mk (init.mk (Within.literal (y:=Screens.ids MainPrivateScreenScan.printedOrder)))))))
  exact (t.left.yes (t.left.right.yes (t.left.right.right.yes
    (req.mk (Within.literal (y:=T.bit true)))))).mono (by decide)


theorem screen_skip (old payload : T) {j : ℕ} (fit : j≤2) :
    Call screenPrepare (closed old (.tag j) payload) (.pair .nil .nil) 20 := by
  apply Call.body
  have t : Within .arg (TreeIO.frame screenPrepareBody (closed old (.tag j) payload) .nil) _ 2 := .arg
  interval_cases j
  · exact (t.left.no Within.literal).mono (by decide)
  · exact (t.left.yes (t.left.right.no Within.literal)).mono (by decide)
  · exact (t.left.yes (t.left.right.yes (t.left.right.right.no Within.literal))).mono (by decide)

theorem screen_unchanged (old : T) :
    Call screenCommit (.pair .nil old) (.pair old (.bit true)) 15 := by
  apply Call.body
  exact ((Within.arg.left.no Within.arg.right).mk (Within.literal (y:=T.bit true))).mono (by decide)

def screened {N : ℕ} (old : T) (row : PrivateChronological.Row N) : ScanResult N row.endpoint.a→T
  | .discarded c=>advanced old row c none
  | .stopped _=>interrupted old row
  | .launch c s _=>launched old row c s.factors

theorem log_factors (fs : SmallPart.Factors) : BitYPrivate.factorsTree fs=Log.factorsTree fs := by
  induction fs with
  | nil => rfl
  | cons pe fs ih =>
    change T.pair (Log.pointTree pe) (BitYPrivate.factorsTree fs)=
      .pair (Log.pointTree pe) (Log.factorsTree fs)
    rw [ih]

theorem screen_commit {N : ℕ} (old : T) (row : PrivateChronological.Row N)
    (r : ScanResult N row.endpoint.a) :
    Call screenCommit (.pair (Screens.closed r) (accept old row)) (.pair (screened old row r) (.bit true)) 90 := by
  apply Call.body
  let e := TreeIO.frame screenCommitBody (.pair (Screens.closed r) (accept old row)) .nil
  have t : Within .arg e (.pair (Screens.closed r) (accept old row)) 2 := .arg
  have x := t.right.right
  cases r with
  | discarded c =>
    have payload := x.left.mk (t.left.right.mk (Within.literal (y:=T.nil)))
    have end' := Within.mk (Within.literal (y:=T.tag 4)) (payload.mk x.right)
    exact ((t.left.yes (t.left.left.no end')).mk (Within.literal (y:=T.bit true))).mono (by decide)
  | stopped r =>
    have end' := Within.mk (Within.literal (y:=T.tag 5)) (x.left.mk x.right)
    exact ((t.left.yes (t.left.left.yes (t.left.left.right.no end'))).mk (Within.literal (y:=T.bit true))).mono (by decide)
  | launch c s p =>
    have end' := Within.mk (Within.literal (y:=T.tag 6)) ((x.left.mk t.left.right).mk x.right)
    have go : Within screenCommitBody e
        (.pair (closed old (.tag 6) (.pair (BitYPrivate.rowTree row) (.pair (counts c) (BitYPrivate.factorsTree s.factors))))
          (.bit true)) 90 := by
      refine ((t.left.yes (t.left.left.yes (t.left.left.right.yes end'))).mk (Within.literal (y:=T.bit true))).mono ?_
      decide
    simpa only [screened,launched,log_factors] using go
end BitTape.Private.Capture.Slot


namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Within Call)
open MainPrivateScreenScan (Counts bumpRow)
open PrivateWordProduct (Records)
open MainInternalChildLoop (Outcome)

theorem factor_skip (old payload : T) {j : ℕ} (fit : j≤5) :
    Call factorPrepare (closed old (.tag j) payload) (.pair .nil .nil) 70 := by
  apply Call.body
  interval_cases j
  · have go := within_eval% factorPrepareBody at (TreeIO.frame factorPrepareBody (closed old (.tag 0) payload) .nil) using []
    exact go.mono (by decide)
  · have go := within_eval% factorPrepareBody at (TreeIO.frame factorPrepareBody (closed old (.tag 1) payload) .nil) using []
    exact go.mono (by decide)
  · have go := within_eval% factorPrepareBody at (TreeIO.frame factorPrepareBody (closed old (.tag 2) payload) .nil) using []
    exact go.mono (by decide)
  · have go := within_eval% factorPrepareBody at (TreeIO.frame factorPrepareBody (closed old (.tag 3) payload) .nil) using []
    exact go.mono (by decide)
  · have go := within_eval% factorPrepareBody at (TreeIO.frame factorPrepareBody (closed old (.tag 4) payload) .nil) using []
    exact go.mono (by decide)
  · have go := within_eval% factorPrepareBody at (TreeIO.frame factorPrepareBody (closed old (.tag 5) payload) .nil) using []
    exact go.mono (by decide)

theorem factor_unchanged (config old : T) :
    Call (factorCommit config) (.pair .nil old) (.pair old (.bit true)) 15 := by
  apply Call.body
  exact ((Within.arg.left.no Within.arg.right).mk (Within.literal (y:=T.bit true))).mono (by decide)

theorem factor_start {N : ℕ} (old ctx : T) (eq : old.right=ctx) (row : PrivateChronological.Row N)
    (c : Counts) (fs : SmallPart.Factors) :
    Call factorPrepare (launched old row c fs) (.pair (FactorScan.input ctx fs) (.bit true)) 100 := by
  apply Call.body
  let e := TreeIO.frame factorPrepareBody (launched old row c fs) .nil
  have t : Within .arg e (launched old row c fs) 2 := .arg
  have x : Within T.arg.snd.snd.snd e ctx 5 := by rw [←eq];exact t.right.right.snd
  have f := t.right.left.right.right
  have out := (x.mk f).mk (Within.literal (y:=T.bit true))
  refine (t.left.yes (t.left.right.yes (t.left.right.right.yes (t.left.right.right.right.yes
    (t.left.right.right.right.right.yes (t.left.right.right.right.right.right.yes
    (t.left.right.right.right.right.right.right.no out))))))).mono ?_
  decide

theorem factor_failed {N : ℕ} (config old : T) (row : PrivateChronological.Row N) (c : Counts) (fs : SmallPart.Factors) :
    Call (factorCommit config) (.pair (FactorScan.tree (.failed : Outcome N Records)) (launched old row c fs))
      (.pair (advanced old row c none) (.bit true)) 70 := by
  apply Call.body
  let e := TreeIO.frame (factorCommitBody config) (.pair (FactorScan.tree (.failed : Outcome N Records)) (launched old row c fs)) .nil
  have t : Within .arg e _ 2 := .arg
  have v := t.right.right.left
  have row := v.left
  have ct := v.right.left
  have o := Within.mk (Within.literal (y:=T.tag 4)) ((row.mk (ct.mk (Within.literal (y:=T.nil)))).mk t.right.right.right)
  exact ((t.left.yes (t.left.left.no o)).mk (Within.literal (y:=T.bit true))).mono (by decide)

theorem factor_reported {N : ℕ} (config old : T) (row : PrivateChronological.Row N) (c : Counts) (fs : SmallPart.Factors)
    (d : ℕ) (hd : GuardedCantorArithmetic.proper N d) :
    Call (factorCommit config) (.pair (FactorScan.tree (.factor d hd : Outcome N Records)) (launched old row c fs))
      (.pair (reported old row d) (.bit true)) 70 := by
  apply Call.body
  let e := TreeIO.frame (factorCommitBody config)
    (.pair (FactorScan.tree (.factor d hd : Outcome N Records)) (launched old row c fs)) .nil
  have t : Within .arg e _ 2 := .arg
  have o := Within.mk (Within.literal (y:=T.tag 7)) ((t.right.right.left.left.mk t.left.right).mk t.right.right.right)
  exact ((t.left.yes (t.left.left.yes (t.left.left.right.yes o))).mk (Within.literal (y:=T.bit true))).mono (by decide)

end BitTape.Private.Capture.Slot


namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Within Call)
open MainPrivateScreenScan (Counts bumpRow)
open PrivateWordProduct (Records)
open MainInternalChildLoop (Outcome)
open TreeIO (width)
set_option maxHeartbeats 4700000
set_option maxRecDepth 27000

def verified {N : ℕ} (old : T) (row : PrivateChronological.Row N) :
    MainPrivateStoppedDriver.SlotReply N Records→T
  | .discarded c=>advanced old row c none
  | .retained c rs=>advanced old row c (some rs)
  | .halted (.factor d)=>reported old row d.val
  | .halted _=>interrupted old row

theorem factor_checked {N Q r raw : ℕ} {config ctx old cap : T} {C J W : ℕ}
    (val : old.right=ctx) (n : old.left.left=num N)
    (params : Call config ctx (.pair (num raw) (.pair cap (.pair (num Q) (num r)))) C)
    (row : PrivateChronological.Row N) (c : Counts) (fs : SmallPart.Factors) (rs : Records)
    (pos : 0<N) (labels : rs.map Prod.fst=fs) (fit : width (Log.recordsTree rs)≤W) (wide : c.rows.size≤J) :
    Call (factorCommit config) (.pair (FactorScan.tree (.row rs : Outcome N Records)) (launched old row c fs))
      (.pair (verified old row (BitPrivateRowVerify.verify N Q r row.endpoint.a fs c (.row rs))) (.bit true))
      (C+FactorScan.testPrice N Q r row.endpoint.a W+15*J+350) := by
  apply Call.body
  let answer := T.pair (FactorScan.tree (.row rs : Outcome N Records)) (launched old row c fs)
  let e := TreeIO.frame (factorCommitBody config) answer .nil
  let p := T.pair (num raw) (.pair cap (.pair (num Q) (num r)))
  let u := TreeIO.frame checkedBody p e
  have t : Within .arg e answer 2 := .arg
  have env := t.right.right.right.snd
  rw [val] at env
  have b := params.run Within.literal env
  have save : Within .arg u p 2 := .arg
  have z : Within T.outer.fst u answer 4 := Within.outer.left
  have v := z.right.right.left
  have rowTree := v.left
  have countsO := v.right.left
  have source := z.right.right.right
  have hn := source.fst.fst
  rw [n] at hn
  have test := (FactorScan.test_call (Q:=Q) (r:=r) (a:=row.endpoint.a) pos labels fit).run
    Within.literal (hn.mk (save.right.right.left.mk (save.right.right.right.mk
      (rowTree.left.left.mk z.left.right))))

  have work : Within checkedBody u (verified old row (BitPrivateRowVerify.verify N Q r row.endpoint.a fs c (.row rs)))
      (FactorScan.testPrice N Q r row.endpoint.a W+15*J+300) := by
    unfold BitPrivateRowVerify.verify
    cases checked : BitPrivateRowVerify.passes N Q r row.endpoint.a fs rs with
    | false =>
      rw [checked] at test
      simp only [checked,Bool.false_eq_true,ite_false,verified]
      have out := Within.mk (Within.literal (y:=T.tag 4))
        ((rowTree.mk (countsO.mk (Within.literal (y:=T.nil)))).mk source)
      exact (test.no out).mono (by omega)
    | true =>
      rw [checked] at test
      simp only [checked,ite_true,verified]
      have newCounts := countsO.left.mk (countsO.right.left.mk ((BitYPre.succ_apply countsO.right.right.left).mk
        (Within.literal (y:=T.nil))))
      have out := Within.mk (Within.literal (y:=T.tag 4))
        ((rowTree.mk (newCounts.mk (z.left.right.mk (Within.literal (y:=T.nil))))).mk source)
      exact (test.yes out).mono (by omega)
  have go := Within.app Within.lam b work
  exact ((t.left.yes (t.left.left.yes (t.left.left.right.no go))).mk (Within.literal (y:=T.bit true))).mono (by omega)

end BitTape.Private.Capture.Slot


namespace BitTape.Private.Capture.Slot
open MainPrivateScreenScan (Counts Caps ScanResult bumpVisit bumpLaunch)
open MainPrivateScreenReports (State)
open ReachedFiveScreenScan (Gate)

def funded {N a : ℕ} (cap : Caps) (rows : ℕ) : ScanResult N a→Prop
  | .discarded c | .launch c _ _=>BitYPrivate.joinedInvariant cap c ∧ c.rows=rows
  | .stopped _=>True

theorem receipt_funded {N a : ℕ} (cap : Caps) (G : Gate N) (pos : 0<N) (js : List (Fin 5))
    (c : Counts) (ok : BitYPrivate.joinedInvariant cap c) (s : MainPrivateScreenReports.State a) (bits t : List Bool) (o : ScanResult N a)
    (hit : (BitScreenTraffic.receipt cap G js c s bits).result=some (o,t)) :
    funded cap c.rows o := by
  induction js generalizing c s bits with
  | nil =>
    have eq := (Prod.mk.inj (Option.some.inj hit)).1
    rw [←eq,←BitLiteralWindowScan.finish_eq pos]
    unfold BitLiteralWindowScan.finish
    split
    · split
      · exact ⟨⟨ok.1,by change c.launches+1≤cap.launches;omega⟩,rfl⟩
      · trivial
    · exact ⟨ok,rfl⟩
  | cons j js ih =>
    by_cases room : c.visits j<cap.visits j
    · simp only [BitScreenTraffic.receipt,ite_eq_left room] at hit
      rcases got : (G j s.remaining s.remaining_pos).read bits with _|⟨r,rest⟩
      · rw [got] at hit; contradiction
      · have h := Screens.visit_allowed ok room
        by_cases pass : MainPrivateScreenReports.passes N j (MainPrivateScreenReports.advance s r)
        · exact ih (bumpVisit c j) h (MainPrivateScreenReports.advance s r) rest
            (by simpa only [got,ite_eq_left pass] using hit)
        · have eq : some (.discarded (bumpVisit c j),rest)=some (o,t) := by
            simpa only [got,ite_eq_right pass] using hit
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
          exact ⟨h,rfl⟩
    · have e : some (.stopped (.visit j),bits)=some (o,t) := by
        simpa only [BitScreenTraffic.receipt,ite_eq_right room] using hit
      have eq := (Prod.mk.inj (Option.some.inj e)).1
      rw [←eq]
      trivial

end BitTape.Private.Capture.Slot
