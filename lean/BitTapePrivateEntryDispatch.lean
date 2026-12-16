module

public import BitTapePrivateEntryEmit

@[expose] public section

/-! Private itinerary at a reached prime. Skipping a cut consumes a level
without consuming a draw or installing a return frame. -/
noncomputable section
namespace BitTape.Private.Entry
open BitXCode (T num integer residue)
open TreeIO (state width)
open BitYCost (Call Within)
open BitYBackend (Rate)
open BitYSource.Forms (region)
open BitYSource.Climb (recursor)
open BitPrivateNumberSchedule (top schedule)
open BitYNumber (topTree schedTree)
open Source (outTree Dispatched dispatchTree childRequest invoke)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitPrivateTopInput (slope)
open BitPrivateSinglePrime (slot)
open MainRoutedSchedule (route)
open BitYSource
open BitYSource.Rank (Request)
open BitCantorBudgetedTrial (execute)
open BitPrivateRecursiveInput (launch legalTest)
open Filter
set_option maxRecDepth 35000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 90000
variable {k N M h j p q : ℕ} {D : T}
namespace Setting
variable (a : Setting k N)

open BitYPre (succ_apply size_apply)
open BitXCode (succCode sizeCode predCode num_zero)
open Climb (test test_run test_le testMax)
open BitYSource.Frame (pred_run)

def tick : T :=
  let inp := T.fst .outer
  let f := T.snd .outer
  let p := inp.snd.snd.fst
  let s := inp.snd.snd.snd
  let h := T.app predCode inp.fst
  let j := T.app succCode inp.snd.fst
  let c := T.snd (.snd .outer)
  let key := T.mk (.literal (.pair (.bit true) .nil)) (.mk c.fst (.mk h j))
  let give := T.app (.literal (emit true)) (.mk key (.mk c.snd
    (.mk p (.mk s (.fst (.snd .arg))))))
  let cut := T.arg.snd.fst.snd.snd.snd.snd.snd.fst
  T.branch (test p T.arg.fst) (.literal .nil)
    (.branch (test p cut) give (.app f (.mk h (.mk j inp.snd.snd))))

def walk : T :=
  let v := T.outer.snd.snd.snd.snd.snd.snd.snd.snd
  T.branch T.arg.fst (.literal .nil)
    (.app (.lam tick) (.app v.snd.snd.fst (.app succCode T.arg.snd.fst)))

def walker := T.pair walk (.pair a.key a.data)
def seek (h j p s : ℕ) := T.pair (num h) (.pair (num j) (.pair (num p) (num s)))
def walkCost (N M : ℕ) := cost N M+2*testMax N M + M + 200*N.size + 2000

theorem tick_ok {y : T} (vis : a.Visible D M) (hj : h+1+j≤N.size.size+5)
    (hy : RLevel ((schedule k N).atLevel (j+1)) y)
    (small : p.size≤3*N.size+1) (s : ZMod p)
    (ih : Call a.walker (seek h (j+1) p s.val) (dispatchTree (a.skip p s h (j+1)))
      (1+(h+1)*walkCost N M)) :
    Within tick (TreeIO.frame tick y (.pair (seek (h+1) j p s.val) a.walker))
      (dispatchTree (a.skip p s (h+1) j))
      (1+(h+1)*walkCost N M+cost N M+2*testMax N M+120*N.size+1200) := by
  let e := TreeIO.frame tick y (.pair (seek (h+1) j p s.val) a.walker)
  have c : Within .arg e y 2 := .arg
  have f : Within .outer e (.pair (seek (h+1) j p s.val) a.walker) 3 := .outer
  have b := c.fst
  rw [show y.left=num ((schedule k N).atLevel (j+1)).bits from hy.1] at b
  have lim := c.snd.fst.snd.snd.snd.snd.snd.fst
  rw [show _ = num ((schedule k N).atLevel (j+1)).frame.cut from hy.2.1.2.2.2.2.2.1] at lim
  have x := f.left.right.right.left
  have q := test_run x b
  have d := test_run x lim
  have fuel := pred_run f.left.left
  have level := succ_apply f.left.right.left
  have j₀ : j+1≤N.size.size+5 := by omega
  have h₁ := BitYPre.size_self N.size
  have h₂ := BitYPre.size_self (h+1)
  have h₃ := BitYPre.size_self j
  have w := (BitYNumber.tables vis.size).widths.level (j+1) j₀
  have bu := test_le small w.1
  have du := test_le small w.2.cut
  rw [skip]
  by_cases big : p≤2^((schedule k N).atLevel (j+1)).bits
  · rw [ite_eq_left big]
    rw [decide_eq_true big] at q
    by_cases low : p≤2^((schedule k N).atLevel (j+1)).frame.cut
    · rw [ite_eq_left low]
      rw [decide_eq_true low] at d
      exact (q.yes (d.yes (ih.run f.right (fuel.mk (level.mk f.left.right.right))))).mono (by omega)
    rw [ite_eq_right low]
    rw [decide_eq_false low] at d
    have key := Within.mk (Within.literal (y:=T.pair (.bit true) .nil)) (f.right.right.left.mk (fuel.mk level))
    have inp := key.mk (f.right.right.right.mk (x.mk (f.left.right.right.right.mk c.snd.fst)))
    have ev := (a.inner_ok vis hy.2.1 j₀ p s h).run Within.literal inp
    exact (q.yes (d.no ev)).mono (by omega)
  rw [ite_eq_right big]
  rw [decide_eq_false big] at q
  exact (q.no Within.literal).mono (by omega)

theorem walk_ok (vis : a.Visible D M) (hj : h+j≤N.size.size+5)
    (small : p.size≤3*N.size+1) (s : ZMod p) :
    Call a.walker (seek h j p s.val) (dispatchTree (a.skip p s h j))
      (1+(h+1)*walkCost N M) := by
  induction h generalizing j with
  | zero =>
    apply Call.body
    have u : Within .arg (.pair (seek 0 j p s.val) a.walker) (seek 0 j p s.val) 2 := .arg
    have no := u.left
    rw [num_zero] at no
    exact (no.no Within.literal).mono (by unfold walkCost;omega)
  | succ h ih =>
    apply Call.body
    let e := T.pair (seek (h+1) j p s.val) a.walker
    have u : Within .arg e (seek (h+1) j p s.val) 2 := .arg
    have z : Within .outer e (.pair a.key a.data) 3 := .outer
    have v := z.right.right.right.right.right.right.right.right
    obtain ⟨y,get,rep⟩ := (BitYNumber.tables vis.size).level (j+1) (by omega)
    have ev := a.tick_ok vis hj rep small s (ih (j:=j+1) (by omega))
    have fetch := get.run v.snd.snd.fst (succ_apply u.right.left)
    have h₁ := BitYPre.size_self N.size
    have h₂ := BitYPre.size_self j
    exact (u.left.positive (by omega) (Within.app .lam fetch ev)).mono (by
      rw [Nat.succ_mul (h+1)]
      unfold walkCost
      omega)

open BitYFlagGates (slopeCost)
def init : T :=
  let d := T.fst (.fst .outer)
  let p := T.snd (.snd (.fst .outer))
  let key := T.fst (.snd (.fst .outer))
  let start := T.mk (.literal (.pair (.bit false) .nil))
    (.mk key (.mk (.app sizeCode (.app sizeCode d.fst)) (.snd .arg)))
  let s := Forms.divider p d.snd.fst d.snd.snd.fst
  let y := T.app d.snd.snd.snd.snd.snd.snd.fst (.fst .arg)
  .app (.literal (emit false)) (.mk start (.mk d (.mk p (.mk s y))))
def boot : T := .app (.lam init) (Choose.pick (.fst (.fst .arg)) (.snd (.snd .arg)))
def initial (D : T) := T.pair (.app (.lam boot)
  (.mk (.app (.literal D) (.fst .arg)) .arg)) .nil
def bootCost (N M : ℕ) :=
  cost N M + Choose.cost N.size + slopeCost N (M+M) + 3*M + 100*N.size + 500

def rootKey (p : ℕ) := T.pair a.key (num p)
def startArg (p : ℕ) := T.pair a.data (a.rootKey p)
theorem init_ok (vis : a.Visible D M) (hp : p.Prime) (le : p≤N) (i : Fin 5) (ρ : T) :
    Within init (TreeIO.frame init (Choose.packet i) (.pair (a.startArg p) ρ))
      (dispatchTree (a.start p i)) (cost N M+slopeCost N (M+M)+M+100*N.size+300) := by
  let e := TreeIO.frame init (Choose.packet i) (.pair (a.startArg p) ρ)
  have t : Within .outer e (.pair (a.startArg p) ρ) 3 := .outer
  have u : Within .arg e (Choose.packet i) 2 := .arg
  have d := t.left.left
  have n := t.left.right.right
  have k := t.left.right.left
  have b := vis.fits.bound
  obtain ⟨m,sl,fee⟩ := Forms.slope_run (on:=True) (N:=N) (M:=M) n d.right.left d.right.right.left
    (fun _=>⟨hp,le,b.2.2.1,b.2.2.2.1⟩)
  have f := fee trivial
  obtain ⟨y,get,rep⟩ := (BitYNumber.tables vis.size).table i
  have tab := get.run d.right.right.right.right.right.right.left u.left
  have dep := size_apply (size_apply d.left)
  have key := Within.mk (Within.literal (y:=T.pair (.bit false) .nil)) (k.mk (dep.mk u.right))
  have ev := (a.outer_ok vis rep p).run Within.literal (key.mk (d.mk (n.mk (sl.mk tab))))
  have h := BitYPre.size_self N.size
  exact ev.mono (by omega)

theorem boot_ok (vis : a.Visible D M) (hp : p.Prime) (le : p≤N) (ρ : T) :
    Within boot (TreeIO.frame boot (a.startArg p) ρ) (dispatchTree (a.start p (slot N p)))
      (bootCost N M-M-20) := by
  let e := TreeIO.frame boot (a.startArg p) ρ
  have t : Within .arg e (a.startArg p) 2 := .arg
  have u := Choose.pick_run t.left.left t.right.right le_rfl (Nat.size_le_size le)
  exact (Within.app .lam u (a.init_ok vis hp le _ (.pair boot ρ))).mono (by unfold bootCost;omega)

theorem initial_ok (vis : a.Visible D M) (hp : p.Prime) (le : p≤N) :
    Call (initial D) (a.rootKey p) (dispatchTree (a.start p (slot N p))) (bootCost N M) := by
  apply Call.body
  let e := T.pair (a.rootKey p) (initial D)
  have t : Within .arg e (a.rootKey p) 2 := .arg
  have z := vis.get.run Within.literal t.left
  exact (Within.app .lam (z.mk t) (a.boot_ok vis hp le e)).mono (by unfold bootCost;omega)

def form (D : T) := T.pair (.mk
  (.branch (.fst (.fst .arg)) (.literal (Forms.body false)) (.literal (Forms.body true)))
  (.fst (.snd (.snd (.snd (.snd (.snd (.app (.literal D) (.fst (.snd .arg)))))))))) .nil

theorem form_call (vis : a.Visible D M) (l : Bool) (h j : ℕ) :
    Call (form D) (a.ctx l h j) (region N a.bad l a.s).f (M+50) := by
  apply Call.body
  have t : Within .arg (.pair (a.ctx l h j) (form D)) (a.ctx l h j) 2 := .arg
  have z := (vis.get.run Within.literal t.right.left).right.right.right.right.right.left
  cases l
  · exact ((t.left.left.no Within.literal).mk z).mono (by omega)
  · exact ((t.left.left.yes Within.literal).mk z).mono (by omega)


def runChild : T :=
  let r := T.fst (.fst .outer)
  let p := T.fst (.snd (.fst .outer))
  let s := T.snd (.snd (.fst .outer))
  let v := T.arg.snd.snd.snd.snd.snd.snd.snd
  let z := T.mk (.literal walk) (.mk r.snd.fst .arg)
  let go := T.app z (.mk r.snd.snd.fst (.mk r.snd.snd.snd (.mk p s)))
  .branch (test p v.fst) (.branch (test p v.snd.fst) (.literal .nil) go)
    (.branch r.fst.fst (.literal (.pair .nil .nil)) (.literal .nil))

def deeper (D : T) := T.pair (.app (.lam runChild)
  (.app (.literal D) (.fst (.snd (.fst .arg))))) .nil

def childKey (l : Bool) (h j p : ℕ) (s : ZMod p) := childRequest (a.ctx l h j) p s
def childCost (N M : ℕ) := 1+(N.size.size+6)*walkCost N M + 2*testMax N M + M + 200

theorem run_ok (vis : a.Visible D M) (l : Bool) (hj : h+j≤N.size.size+5)
    (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p) (ρ : T) :
    Within runChild (TreeIO.frame runChild a.data (.pair (a.childKey l h j p s) ρ))
      (dispatchTree (a.choose l p s h j)) (childCost N M-M-40) := by
  let e := TreeIO.frame runChild a.data (.pair (a.childKey l h j p s) ρ)
  have u : Within .arg e a.data 2 := .arg
  have x : Within .outer e (.pair (a.childKey l h j p s) ρ) 3 := .outer
  have r := x.left.left
  have n := x.left.right.left
  have v := u.right.right.right.right.right.right.right
  have w := BitYNumber.tables vis.size
  have top := v.fst
  rw [show _ = num (schedule k N).terminal from w.schedule.1] at top
  have endp := v.snd.fst
  rw [show _ = num (schedule k N).maxLabel from w.schedule.2.1] at endp
  have q := test_run n top
  have d := test_run n endp
  have bu := test_le small w.widths.terminal
  have du := test_le small w.widths.maxLabel
  unfold choose
  by_cases lo : p≤2^(schedule k N).terminal
  · rw [ite_eq_left lo]
    rw [decide_eq_true lo] at q
    cases l
    · exact (q.yes (r.left.left.no Within.literal)).mono (by unfold childCost;omega)
    · exact (q.yes (r.left.left.yes Within.literal)).mono (by unfold childCost;omega)
  rw [ite_eq_right lo]
  rw [decide_eq_false lo] at q
  by_cases hi : p≤2^(schedule k N).maxLabel
  · rw [ite_eq_left hi]
    rw [decide_eq_true hi] at d
    have sl := x.left.right.right
    rw [BitYPre.residue_pos pos] at sl
    have arg := r.right.right.left.mk (r.right.right.right.mk (n.mk sl))
    have code := Within.mk (Within.literal (y:=walk)) (r.right.left.mk u)
    have go := (a.walk_ok vis hj small s).run code arg
    have b := Nat.mul_le_mul_right (walkCost N M) (show h+1≤N.size.size+6 by omega)
    exact (q.no (d.yes go)).mono (by unfold childCost;omega)
  rw [ite_eq_right hi]
  rw [decide_eq_false hi] at d
  exact (q.no (d.no Within.literal)).mono (by unfold childCost;omega)

theorem deeper_ok (vis : a.Visible D M) (l : Bool) (hj : h+j≤N.size.size+5)
    (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p) :
    Call (deeper D) (a.childKey l h j p s)
      (dispatchTree (a.choose l p s h j)) (childCost N M) := by
  apply Call.body
  let e := T.pair (a.childKey l h j p s) (deeper D)
  have x : Within .arg e (a.childKey l h j p s) 2 := .arg
  have z := vis.get.run Within.literal x.left.right.left
  exact (Within.app .lam z (a.run_ok vis l hj small pos s (deeper D))).mono (by unfold childCost;omega)

def dispatch (D : T) := T.pair (.branch (.snd (.fst (.fst .arg)))
  (.app (.literal (deeper D)) .arg) (.app (.literal (initial D)) .arg)) .nil

def Marked (a : Setting k N) : Prop :=
  ∃ b c d f, a.key=.pair (.pair b (.pair c d)) f

theorem root_get (vis : a.Visible D M) (tag : a.Marked) (hp : p.Prime) (le : p≤N) :
    Call (dispatch D) (a.rootKey p) (dispatchTree (a.start p (slot N p))) (bootCost N M+20) := by
  apply Call.body
  have t : Within .arg (.pair (a.rootKey p) (dispatch D)) (a.rootKey p) 2 := .arg
  obtain ⟨b,c,d,f,eq⟩ := tag
  have u := t.left
  rw [eq] at u
  exact (u.left.right.yes ((a.initial_ok vis hp le).run Within.literal t)).mono (by omega)

theorem next_get (vis : a.Visible D M) (l : Bool) (hj : h+j≤N.size.size+5)
    (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p) :
    Call (dispatch D) (a.childKey l h j p s)
      (dispatchTree (a.choose l p s h j)) (childCost N M+20) := by
  apply Call.body
  have t : Within .arg (.pair (a.childKey l h j p s) (dispatch D)) (a.childKey l h j p s) 2 := .arg
  exact (t.left.left.right.no ((a.deeper_ok vis l hj small pos s).run Within.literal t)).mono (by omega)

end Setting
end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.Setting.next_get
#print axioms BitTape.Private.Entry.Setting.root_get
