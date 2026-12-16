module

public import BitTapePrivateCaptureData
public import BitTapeScreenReportPrivateHeader
public import BitYScreenOverhead
public import BitTapeScreenReportWidth
public import BitTapeSuspend

@[expose] public section

/-! A private screen consumes one report on each visited band. The
pending index list and the bounded cofactor state survive the report. -/
noncomputable section
namespace BitTape.Private.Screens
open BitXCode (T num)
open BitYCost (Call Within)
open BitYScreen (stateTree)
open MainPrivateScreenScan (Counts Caps ScanResult Exhaustion)
open MainPrivateScreenReports (State Report)
open TreeIO (state width)
set_option maxHeartbeats 3000000
set_option maxRecDepth 27000

variable {N a : ℕ}

def ids (js : List (Fin 5)) := BitYPrivate.listTree (fun j=>num j.val) js

/-- Emitted fields are fixed projections of the request. -/
def live (k N a : ℕ) (cap : Caps) (c : Counts) (s : MainPrivateScreenReports.State a) (js : List (Fin 5)) :=
  T.pair (num k) (.pair (num N) (.pair (num a)
    (.pair (Capture.config cap) (.pair (Capture.counts c) (.pair (stateTree s) (ids js))))))

def reason : Exhaustion → T
  | .visit i=>.pair (.tag 0) (num i.val)
  | .launch=>.pair (.tag 1) .nil
  | .raw=>.pair (.tag 2) .nil

def closed : ScanResult N a → T
  | .discarded c=>.pair (.tag 0) (Capture.counts c)
  | .stopped r=>.pair (.tag 1) (reason r)
  | .launch c s _=>.pair (.tag 2) (.pair (Capture.counts c) (BitYPrivate.factorsTree s.factors))

def pK (x : T) := x.fst
def pN (x : T) := x.snd.fst
def pA (x : T) := x.snd.snd.fst
def pCap (x : T) := x.snd.snd.snd.fst
def pCount (x : T) := x.snd.snd.snd.snd.fst
def pState (x : T) := x.snd.snd.snd.snd.snd.fst
def pIds (x : T) := x.snd.snd.snd.snd.snd.snd

def zero (x : T) := T.mk x (.literal .nil)
def one (x : T) := T.mk x (.literal (.bit true))
def pair (x y : T) := T.mk x y
def tag (i : ℕ) (x : T) := T.mk (.literal (.tag i)) x
def nilAnswer := T.literal (.pair .nil .nil)
def capCompare (x : T) :=
  T.app (.app BitXCode.ltCode (.app (pCount x).fst (pIds x).fst)) (.app (pCap x).fst (pIds x).fst)

def prepareBody : T :=
  let x := T.arg
  let req := pair (pK x) (pair (pN x) (pair (pIds x).fst (pState x).snd.fst))
  .branch (pIds x) nilAnswer (.branch (capCompare x) nilAnswer (one req))
def prepareCode := T.pair prepareBody .nil

def launchCounts (x : T) :=
  pair (pCount x).fst (pair (.app BitXCode.succCode (pCount x).snd.fst) (pCount x).snd.snd)

def finalBody : T :=
  let x := T.arg
  let check := T.app (.app (.app BitYScreen.readyCode (pA x)) (pN x)) (pState x)
  let can := T.app (.app BitXCode.ltCode (pCount x).snd.fst) (pCap x).snd.fst
  let okay := zero (tag 2 (pair (launchCounts x) (pState x).fst))
  let no := zero (tag 1 (.literal (reason .launch)))
  .branch check (zero (tag 0 (pCount x))) (.branch can no okay)
def finalCode := T.pair finalBody .nil

def saveTail : T :=
  let old := T.outer.snd.snd.fst.snd
  let c := pair (pK old) (pair (pN old) (pair (pA old) (pair (pCap old)
    (pair .arg (pair T.outer.fst (pIds old).snd)))))
  let test := T.app (.app (.app (.app BitYScreen.passCode (pA old)) (pN old)) (pIds old).fst) T.outer.fst
  .branch test (zero (tag 0 .arg)) (one c)

def saveBody : T :=
  let o := T.outer.fst.snd
  let updated := T.app (.app BitYVisit.code (pCount o)) (pIds o).fst
  .app (.lam saveTail) updated

def reportExpr (x y : T) : T :=
  .app (.app (.app (.app (.app (.app BitYScreen.updateCode (pN x)) (pA x)) (.literal .nil))
    (pIds x).fst) (pState x)) y

def commitBody : T :=
  let x := T.arg.snd
  let quit := zero (tag 1 (tag 0 (pIds x).fst))
  .branch (.fst .arg) (.branch (pIds x) (.app (.literal finalCode) x) quit)
    (.app (.lam saveBody) (reportExpr x T.arg.fst))
def commitCode := T.pair commitBody .nil

def lap (P : Draw.Block Pair.Port) := Suspend.step prepareCode commitCode P
def block (P : Draw.Block Pair.Port) := (lap P).again .second

end BitTape.Private.Screens

/-! Determine whether the next report is funded or the screen packet
has reached an exit. This control does not read the fair tape. -/
noncomputable section
namespace BitTape.Private.Screens
open BitXCode (T num)
open BitYCost (Within Call)
open MainPrivateScreenScan (Caps Counts ScanResult)
open MainPrivateScreenReports (State)
open TreeIO (width)
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000

variable {N a k : ℕ}

def prepareFare (_ : Caps) (W : ℕ) := 50*W+400

theorem compare {ρ P : T} {j : Fin 5} {k N a n : ℕ} {s : MainPrivateScreenReports.State a} {c : Counts} {cap : Caps} {js : List (Fin 5)}
    (t : Within P ρ (live k N a cap c s (j::js)) n) :
    Within (capCompare P) ρ (.bit (decide (c.visits j<cap.visits j)))
      (4*n+38*min (c.visits j).size (cap.visits j).size+210) := by
  have z := t.right.right.right.right.right.right.left
  have cc : Within (pCount P).fst ρ (BitYVisit.reader c.visits) (n+6) := t.right.right.right.right.left.left
  have cp : Within (pCap P).fst ρ (BitYVisit.reader cap.visits) (n+5) := t.right.right.right.left.left
  have v := (BitYVisit.read c.visits j).run cc z
  have u := (BitYVisit.read cap.visits j).run cp z
  exact (BitYPre.lt_apply v u).mono (by omega)

theorem prepare_nil (k N a : ℕ) (cap : Caps) (c : Counts) (s : MainPrivateScreenReports.State a) :
    Call prepareCode (live k N a cap c s []) (.pair .nil .nil) 20 := by
  apply Call.body
  have t : Within .arg (TreeIO.frame prepareBody (live k N a cap c s []) .nil) _ 2 := .arg
  exact (t.right.right.right.right.right.right.no Within.literal).mono (by decide)

theorem prepare_empty (k N a : ℕ) (cap : Caps) (c : Counts) (s : MainPrivateScreenReports.State a) (j : Fin 5) (js : List (Fin 5))
    (h : ¬c.visits j<cap.visits j) (W : ℕ) (w : (cap.visits j).size≤W) :
    Call prepareCode (live k N a cap c s (j::js)) (.pair .nil .nil) (prepareFare cap W) := by
  apply Call.body
  have t : Within .arg (TreeIO.frame prepareBody (live k N a cap c s (j::js)) .nil) _ 2 := .arg
  have b := compare t
  rw [decide_eq_false h] at b
  have q := t.right.right.right.right.right.right
  refine (q.yes (b.no Within.literal)).mono ?_
  have m := (min_le_right (c.visits j).size (cap.visits j).size).trans w
  unfold prepareFare
  omega

theorem prepare_go (k N a : ℕ) (cap : Caps) (c : Counts) (s : MainPrivateScreenReports.State a) (j : Fin 5) (js : List (Fin 5))
    (h : c.visits j<cap.visits j) (W : ℕ) (w : (cap.visits j).size≤W) :
    Call prepareCode (live k N a cap c s (j::js)) (.pair (ScreenReport.privateInput k N j s.remaining) (.bit true))
      (prepareFare cap W) := by
  apply Call.body
  have t : Within .arg (TreeIO.frame prepareBody (live k N a cap c s (j::js)) .nil) _ 2 := .arg
  have b := compare t
  rw [decide_eq_true h] at b
  have q := t.right.right.right.right.right.right
  have x := t.left.mk (t.right.left.mk (q.left.mk t.right.right.right.right.right.left.right.left))
  refine (q.yes (b.yes (x.mk Within.literal))).mono ?_
  have m := (min_le_right (c.visits j).size (cap.visits j).size).trans w
  unfold prepareFare
  omega

theorem stop_visit (k N a : ℕ) (cap : Caps) (c : Counts) (s : MainPrivateScreenReports.State a) (j : Fin 5) (js : List (Fin 5)) :
    Call commitCode (.pair .nil (live k N a cap c s (j::js))) (.pair (closed (.stopped (.visit j) : ScanResult N a)) .nil) 35 := by
  apply Call.body
  let e := TreeIO.frame commitBody (.pair .nil (live k N a cap c s (j::js))) .nil
  have t : Within .arg e (.pair .nil (live k N a cap c s (j::js))) 2 := .arg
  have q := t.right.right.right.right.right.right.right
  have u := Within.mk (Within.literal (y:=.tag 1)) (Within.mk (Within.literal (y:=.tag 0)) q.left)
  exact (t.left.no (q.yes (u.mk Within.literal))).mono (by decide)

end BitTape.Private.Screens

/-! The finish test either commits the launch counter or returns with
the exact discarded or exhausted tag. -/
noncomputable section
namespace BitTape.Private.Screens
open BitXCode (T num)
open BitYCost (Within Call)
open MainPrivateScreenScan (Caps Counts ScanResult bumpLaunch)
open MainPrivateScreenReports (State)
open TreeIO (width)
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000

def finalFare (N W : ℕ) := BitYScreen.readyFee N.size+60*W+600

theorem finish_call {k N a : ℕ} (pos : 0<N) (fit : a≤N) (cap : Caps) (c : Counts) (s : MainPrivateScreenReports.State a)
    (W : ℕ) (cp : cap.launches.size≤W) (cur : c.launches.size≤W) :
    Call finalCode (live k N a cap c s [])
      (.pair (closed (BitLiteralWindowScan.finish pos cap c s)) .nil)
      (finalFare N W) := by
  apply Call.body
  let e := TreeIO.frame finalBody (live k N a cap c s []) .nil
  have t : Within .arg e (live k N a cap c s []) 2 := .arg
  have ha : Within (pA .arg) e (num a) 5 := t.right.right.left
  have hn : Within (pN .arg) e (num N) 4 := t.right.left
  have hst : Within (pState .arg) e (BitYScreen.stateTree s) 8 := t.right.right.right.right.right.left
  have ct : Within (pCount .arg) e (Capture.counts c) 7 := t.right.right.right.right.left
  have ca : Within (pCap .arg) e (Capture.config cap) 6 := t.right.right.right.left
  have test : Within (.app (.app (.app BitYScreen.readyCode (pA .arg)) (pN .arg)) (pState .arg)) e
      (.bit (BitPrivateBandTest.ready N s)) (BitYScreen.readyFee N.size+25) := by
    have h := BitYScreen.checked N s (BitYScreen.state_repr s) le_rfl (Nat.size_le_size fit) e
    exact (Within.app (.app (.app .lam ha .lam) hn .lam) hst h).mono (by omega)
  have lt := BitYPre.lt_apply ct.right.left ca.right.left
  have lim := (min_le_right c.launches.size cap.launches.size).trans cp
  by_cases h : BitPrivateBandTest.ready N s=true
  · rw [BitLiteralWindowScan.finish,dite_eq_left h]
    rw [h] at test
    by_cases more : c.launches<cap.launches
    · rw [ite_eq_left more]
      rw [decide_eq_true more] at lt
      have ct' := ct.left.mk ((BitYPre.succ_apply ct.right.left).mk ct.right.right)
      have out := Within.mk (Within.mk (Within.literal (y:=T.tag 2)) (ct'.mk hst.left)) (Within.literal (y:=.nil))
      refine (test.yes (lt.yes out)).mono ?_
      unfold finalFare
      omega
    · rw [ite_eq_right more]
      rw [decide_eq_false more] at lt
      have no := Within.mk (Within.mk (Within.literal (y:=T.tag 1)) (Within.literal (ρ:=e) (y:=reason .launch)))
        (Within.literal (y:=.nil))
      refine (test.yes (lt.no no)).mono ?_
      unfold finalFare
      omega
  · rw [BitLiteralWindowScan.finish,dite_eq_right h]
    rw [Bool.eq_false_iff.mpr h] at test
    have no := Within.mk (Within.mk (Within.literal (y:=T.tag 0)) ct) (Within.literal (y:=.nil))
    refine (test.no no).mono ?_
    unfold finalFare
    omega

theorem commit_nil {k N a : ℕ} (pos : 0<N) (fit : a≤N) (cap : Caps) (c : Counts) (s : MainPrivateScreenReports.State a)
    (W : ℕ) (cp : cap.launches.size≤W) (cur : c.launches.size≤W) :
    Call commitCode (.pair .nil (live k N a cap c s []))
      (.pair (closed (BitLiteralWindowScan.finish pos cap c s)) .nil) (finalFare N W+30) := by
  apply Call.body
  have t : Within .arg (TreeIO.frame commitBody (.pair .nil (live k N a cap c s [])) .nil) _ 2 := .arg
  have run := (finish_call (k:=k) pos fit cap c s W cp cur).run Within.literal t.right
  exact (t.left.no (t.right.right.right.right.right.right.right.no run)).mono (by omega)

end BitTape.Private.Screens

/-! Decode the stopped report, update its cofactor and consume one
visit from the current slot before branching on the band predicate. -/
noncomputable section
namespace BitTape.Private.Screens
open BitXCode (T num)
open BitYCost (Within Call)
open MainPrivateScreenScan (Caps Counts ScanResult bumpVisit)
open MainPrivateScreenReports (State Report)
open BitYScreen (stateTree)
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000

def afterReport {N k a : ℕ} (pos : 0<N) (cap : Caps) (c : Counts) (s : MainPrivateScreenReports.State a)
    (j : Fin 5) (js : List (Fin 5)) (r : Report N j s.remaining) :=
  let next := BitLiteralWindowScan.update pos j s r
  if BitPrivateBandTest.passes N j next then
    T.pair (live k N a cap (bumpVisit c j) next js) (.bit true)
  else T.pair (closed (.discarded (bumpVisit c j) : ScanResult N a)) .nil

def reportFare (N W : ℕ) :=
  BitYScreen.updateFee N.size + BitYScreen.passFee N.size + BitYVisit.price W 40 + 800

theorem report_call {k N a : ℕ} (pos : 0<N) (fit : a≤N) (cap : Caps) (c : Counts) (s : MainPrivateScreenReports.State a)
    (j : Fin 5) (js : List (Fin 5)) (r : Report N j s.remaining) (W : ℕ)
    (cw : ∀ i,(c.visits i).size≤W) (cheap : BitYScreen.Nice r) :
    Call commitCode (.pair (ScreenReport.privateOutput r) (live k N a cap c s (j::js)))
      (afterReport (k:=k) pos cap c s j js r) (reportFare N W) := by
  apply Call.body
  let old := live k N a cap c s (j::js)
  let report := ScreenReport.privateOutput r
  let e := TreeIO.frame commitBody (.pair report old) .nil
  let s' := BitLiteralWindowScan.update pos j s r
  let u := TreeIO.frame saveBody (stateTree s') e
  let c' := bumpVisit c j
  have t : Within .arg e (.pair report old) 2 := .arg
  have x := t.right
  have rep : BitYScreen.ReportR N j s.remaining r report := ⟨rfl,rfl,trivial⟩
  have z := BitYScreen.updating pos s r (BitYScreen.state_repr s) rep e
  have update : Within (reportExpr T.arg.snd T.arg.fst) e (stateTree s') (BitYScreen.updateFee N.size+100) := by
    have h := BitYScreen.update_bound fit cheap
    change Within _ e _ _
    exact (Within.app (.app (.app (.app (.app (.app .lam x.right.left .lam) x.right.right.left .lam)
      .literal .lam) x.right.right.right.right.right.right.left .lam) x.right.right.right.right.right.left .lam)
      t.left z).mono (by omega)
  have keep : Within T.outer.fst.snd u old 5 := Within.outer.left.right
  have count : Within (pCount T.outer.fst.snd) u (Capture.counts c) 10 := keep.right.right.right.right.left
  have index : Within (pIds T.outer.fst.snd).fst u (num j.val) 12 := keep.right.right.right.right.right.right.left
  have upd := BitYVisit.filled (t:=Capture.counts c) (j:=j) (ρ:=u) (BitYVisit.read c.visits) cw
  have updateCount : Within (.app (.app BitYVisit.code (pCount T.outer.fst.snd)) (pIds T.outer.fst.snd).fst) u
      (Capture.counts c') (BitYVisit.price W 40+28) :=
    (Within.app (.app .lam count .lam) index upd).mono (by omega)
  let w := TreeIO.frame saveTail (Capture.counts c') u
  have u₀ : Within .outer w u 3 := .outer
  have old₀ : Within (T.outer.snd.snd.fst.snd) w old 7 := u₀.right.right.left.right
  have st : Within T.outer.fst w (stateTree s') 4 := u₀.left
  have test : Within (.app (.app (.app (.app BitYScreen.passCode (pA T.outer.snd.snd.fst.snd)) (pN T.outer.snd.snd.fst.snd)) (pIds T.outer.snd.snd.fst.snd).fst) T.outer.fst) w (.bit (BitPrivateBandTest.passes N j s')) (BitYScreen.passFee N.size+50) := by
    have h := BitYScreen.passed N j s' (BitYScreen.state_repr s') le_rfl (Nat.size_le_size fit) w
    exact (Within.app (.app (.app (.app .lam old₀.right.right.left .lam) old₀.right.left .lam)
      old₀.right.right.right.right.right.right.left .lam) st h).mono (by omega)
  have ready : Within saveTail w (afterReport (k:=k) pos cap c s j js r) (BitYScreen.passFee N.size+160) := by
    unfold afterReport
    change Within saveTail w (if BitPrivateBandTest.passes N j s' then _ else _) _
    cases hp : BitPrivateBandTest.passes N j s' with
    | true =>
      rw [hp] at test
      simp only [ite_true]
      have body := old₀.left.mk (old₀.right.left.mk (old₀.right.right.left.mk
        (old₀.right.right.right.left.mk ((Within.arg : Within .arg w (Capture.counts c') 2).mk
          (st.mk old₀.right.right.right.right.right.right.right)))))
      refine (test.yes (body.mk (Within.literal (y:=T.bit true)))).mono ?_
      omega
    | false =>
      rw [hp] at test
      simp only [Bool.false_eq_true,ite_false]
      refine (test.no ((Within.mk (Within.literal (y:=T.tag 0)) Within.arg).mk Within.literal)).mono ?_
      omega
  have recv := Within.app Within.lam updateCount ready
  exact (t.left.yes (Within.app Within.lam update recv)).mono (by unfold reportFare; omega)

end BitTape.Private.Screens

/-! Bound each cofactor state by the available binary widths. -/
noncomputable section
namespace BitTape.Private.Screens
open MainPrivateScreenReports (Report State)
open TreeIO (width)
open BitYBackend (Rate)
open BitYPrivate (nodes)
set_option maxHeartbeats 4000000
set_option maxRecDepth 27000

theorem factor_sizes {fs : SmallPart.Factors} {N : ℕ} (legal : ∀ pe∈fs, pe.1.Prime ∧ 0<pe.2)
    (fit : SmallPart.value fs≤N) : ∀ pe∈fs, pe.1.size≤N.size ∧ pe.2.size≤N.size := by
  induction fs with
  | nil => intro _ h; cases h
  | cons p ps ih =>
    intro pe mem
    have n := legal p List.mem_cons_self
    have r := fun x e=>legal x (List.mem_cons_of_mem p e)
    have tp := BitYScreen.value_le r
    have pp : 0<p.1^p.2 := Nat.pow_pos n.1.pos
    have rest : 0<SmallPart.value ps := (Nat.pow_pos (by decide) : 0<2^ps.length).trans_le tp
    change p.1^p.2*SmallPart.value ps≤N at fit
    have x := (Nat.le_mul_of_pos_right _ rest).trans fit
    have y := (Nat.le_mul_of_pos_left _ pp).trans fit
    rcases List.mem_cons.mp mem with eq|h
    · subst pe
      have walk : p.1≤p.1^p.2 := Nat.le_self_pow (by omega) _
      have exp : 2^p.2≤p.1^p.2 := Nat.pow_le_pow_left n.1.two_le _
      have sz := Nat.size_le_size (exp.trans x)
      rw [Nat.size_pow] at sz
      exact ⟨Nat.size_le_size (walk.trans x),(BitYPre.size_self p.2).trans (by omega)⟩
    · exact ih r y pe h


theorem factors_width {fs : SmallPart.Factors} {N : ℕ}
    (sizes : ∀ pe∈fs, pe.1.size≤N.size ∧ pe.2.size≤N.size) :
    width (BitYPrivate.factorsTree fs)≤(8*N.size+4)*fs.length+1 := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    have old := ih (fun q h=>sizes q (List.mem_cons_of_mem _ h))
    obtain ⟨h,k⟩ := sizes p List.mem_cons_self
    have x := BitTape.Genus.width_num p.1
    have z := BitTape.Genus.width_num p.2
    simp only [BitYPrivate.factorsTree,BitYPrivate.factorTree,TreeIO.pair_width,List.length_cons,Nat.mul_succ]
    omega

def shape (N : ℕ) := (8*N.size+4)*N.size+4*N.size+40

theorem state_width {N a : ℕ} (s : MainPrivateScreenReports.State a) (fit : a≤N) : width (BitYScreen.stateTree s) ≤ shape N := by
  have prod := (Nat.le_mul_of_pos_right (SmallPart.value s.factors) s.remaining_pos).trans (s.product.le.trans fit)
  have ws := factor_sizes s.valid prod
  have wf := factors_width ws
  have count := (BitYScreen.limits s).2.1.trans (Nat.size_le_size fit)
  have rem := BitTape.Genus.width_num s.remaining
  have rs := Nat.size_le_size ((BitYScreen.limits s).2.2.trans fit)
  have box : width BitYScreen.proofData≤15 := by decide
  have out := Nat.mul_le_mul_left (8*N.size+4) count
  simp only [BitYScreen.stateTree,TreeIO.pair_width,shape]
  omega

def reportWidth (N : ℕ) := 64*(N.size+1)*(5*N.size+4)+(5*N.size+4)*BitYPrivate.extractUnit N.size+5

open FastEllipticMergedReport (positive)
theorem report_width {N a : ℕ} {i : Fin 5} {r : Report N i a} (fit : a≤N) (nice : BitYScreen.Nice r) :
    width (ScreenReport.privateOutput r)≤reportWidth N := by
  let b := MainPrivateScreenReports.baseCutoff N i
  have fit' := (Nat.le_of_dvd (positive r.base)
    (FastEllipticMergedReport.residualDvd b r.base)).trans fit
  have base := ScreenReport.tree_width b r.base fit
  have fast := ScreenReport.tree_width (MainPrivateScreenReports.cutoff N i) r.fast fit'
  have basePrice := nice.1 (y:=b) (Nat.size_le_size fit)
  have fastPrice := nice.2.2.1 (y:=MainPrivateScreenReports.cutoff N i) (Nat.size_le_size fit')
  have count : nodes r.base+nodes r.fast≤5*N.size+4 := by
    have hp := BitYPre.potential_size a
    have ha := Nat.size_le_size fit
    have z := nice.2.1
    have w := nice.2.2.2
    omega
  have p := Nat.mul_le_mul_left (64*(N.size+1)) count
  have q := Nat.mul_le_mul_right (BitYPrivate.extractUnit N.size) count
  rw [Nat.mul_add] at p
  rw [Nat.add_mul] at q
  unfold reportWidth ScreenReport.privateOutput
  simp only [TreeIO.pair_width,TreeIO.nil_width]
  omega

end BitTape.Private.Screens
