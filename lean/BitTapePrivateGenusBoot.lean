module

public import BitTapePrivateGenusDivide
public import BitTapePrivateForestSource
public import BitYPrivateTreeRun
public import BitTapePrivateRawPair

@[expose] public section

/-! Reify the exact reached node schedule and the deterministic branch
result. The trial-division search is already executed before the branch. -/
noncomputable section
namespace BitTape.Private.Genus
open BitXCode (T num eqCode)
open BitYCost (Within Call)
open BitYPre (outcomeTree prepareTree optionTree reportedTree powerTree)
open SmallFactorDispatcher (Outcome)
open GuardedCantorRecognition (cutoff cutoffBits)
open TreeIO (state width)
set_option maxHeartbeats 4800000
set_option maxRecDepth 26000

def cfg (y L : ℕ) := T.pair (num y) (num L)
def input (y L h a : ℕ) := Forest.request (cfg y L) h a
def allot (y L : ℕ) := SmallPart.trials (cutoffBits y) L

def params (a z count : ℕ) := T.pair (num a) (.pair (num z) (num count))

noncomputable def bootBody : T :=
  let collect := T.mk (.mk (.snd (.snd (.fst .outer))) .arg) (.literal (.bit true))
  .app (.lam collect) (.app (.lam (BitYSeed.body BitYPrivate.tree_schedule_fast)) (.fst .arg))
noncomputable def bootCode := T.pair bootBody .nil

def bootVisits (y L : ℕ) := (y.size+L.size+2)^BitYSeed.exp BitYPrivate.tree_schedule_fast+50

theorem boot_call (y L h a : ℕ) :
    Call bootCode (input y L h a) (.pair (params a (cutoff y) (allot y L)) (.bit true)) (bootVisits y L) := by
  apply Call.body
  let e := TreeIO.frame bootBody (input y L h a) .nil
  let f := BitYSeed.body BitYPrivate.tree_schedule_fast
  have arg : Within .arg e (input y L h a) 2 := .arg
  have g := BitYSeed.priced BitYPrivate.tree_schedule_fast (y,L) (.pair f e)
  have v := Within.app (b:=f) Within.lam arg.left g
  -- `outer` is the old environment, whose left field is the incoming request.
  let collect := T.mk (.mk (.snd (.snd (.fst .outer))) .arg) (.literal (.bit true))
  have body : Within collect (TreeIO.frame collect (BitYPrivate.scheduleValue (y,L)) e)
      (.pair (params a (cutoff y) (allot y L)) (.bit true)) 12 :=
    (Within.mk (Within.mk Within.outer.left.right.right Within.arg) Within.literal).mono (by decide)
  change Within bootBody e _ _
  exact (Within.app Within.lam v body).mono (by dsimp only [bootVisits,BitYPrivate.scheduleWidth]; omega)

def divBody : T :=
  let a := T.fst .arg
  let z := T.fst (.snd .arg)
  let next := T.app BitXCode.succCode z
  let cap := T.branch (.app (.app BitXCode.leCode a) next) next a
  .mk (.mk a (.mk (.literal .nil) cap)) (.literal (.bit true))
def divCode := T.pair divBody .nil

theorem div_call (a z c : ℕ) : Call divCode (params a z c) (.pair (Divide.source a 0 (min a (z+1))) (.bit true))
    (50*(a.size+z.size)+150) := by
  apply Call.body
  let e := TreeIO.frame divBody (params a z c) .nil
  have v : Within .arg e (params a z c) 2 := .arg
  have n := v.left
  have t := BitYPre.succ_apply v.right.left
  have le := BitYPre.le_apply n t
  have m := min_le_left a.size (z+1).size
  have emit {p y : T} {i : ℕ} (u : Within p e y i) :=
    Within.mk (Within.mk n (Within.mk (Within.literal (y:=.nil)) u)) (Within.literal (y:=T.bit true))
  by_cases cmp : a≤z+1
  · rw [decide_eq_true cmp] at le
    rw [min_eq_left cmp]
    exact (emit (le.yes n)).mono (by omega)
  · rw [decide_eq_false cmp] at le
    rw [min_eq_right (by omega)]
    exact (emit (le.no t)).mono (by omega)

end BitTape.Private.Genus
