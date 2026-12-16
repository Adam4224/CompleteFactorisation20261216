module

public import BitTapePrivateQuery
public import BitYPreWalkCost

@[expose] public section

/-! Logical local registers for a depth-first cofactor walk. A pending
frame stores only a right child or the partial result needed to join it. -/
namespace BitTape.Private.Forest
open BitXCode (T num)
open TreeIO (width)
open BitYCost (Within Call)
open BitYPre (eq_apply)
open SmallFactorDispatcher (Outcome)

def job (h a : ℕ) := T.pair (num h) (num a)
def request (cfg : T) (h a : ℕ) := T.pair cfg (job h a)

def askState (cfg : T) (h a : ℕ) (stack : T) :=
  T.pair cfg (.pair (.pair .nil (job h a)) stack)
def retState (cfg t stack : T) := T.pair cfg (.pair (.pair (.bit true) t) stack)

def wantRight (h d b : ℕ) := T.pair (.tag 0) (.pair (num h) (.pair (num d) (num b)))
def wantJoin (a b : ℕ) (t : T) := T.pair (.tag 1) (.pair (num a) (.pair (num b) t))
def wantPower (a e : ℕ) := T.pair (.tag 2) (.pair (num a) (num e))

def askM (cfg h a stack : T) := T.mk cfg (.mk (.mk (.literal .nil) (.mk h a)) stack)
def retM (cfg t stack : T) := T.mk cfg (.mk (.mk (.literal (.bit true)) t) stack)
def reportM (state : T) (active : Bool) := T.mk state (.literal (.bit active))

def prepareBody (skipOne : Bool) : T :=
  let work := T.fst (.snd .arg)
  let args := T.snd work
  let blank := (T.pair .nil .nil).literal
  let present := reportM (.mk (.fst .arg) args) true
  let select := if skipOne then
    T.branch (.app (.app BitXCode.eqCode (.snd args)) (.literal (num 1))) present blank
    else present
  .branch (.fst work) (.branch (.fst args) blank select) blank

def prepareCode (skipOne : Bool) := T.pair (prepareBody skipOne) .nil

def prepareFee (a : ℕ) := 100*a.size+1000

theorem prepare_return (skip : Bool) (cfg t stack : T) :
    Call (prepareCode skip) (retState cfg t stack) (.pair .nil (.bit false)) (prepareFee 0) := by
  apply Call.body
  exact (Within.arg.right.left.left.yes Within.literal).mono (by decide)

theorem prepare_zero (skip : Bool) (cfg stack : T) (a : ℕ) :
    Call (prepareCode skip) (askState cfg 0 a stack) (.pair .nil (.bit false)) (prepareFee a) := by
  apply Call.body
  let e := TreeIO.frame (prepareBody skip) (askState cfg 0 a stack) .nil
  have v : Within (.fst (.snd (.fst (.snd .arg)))) e .nil 6 := by
    rw [←BitXCode.num_zero]
    exact Within.arg.right.left.right.left
  exact (Within.arg.right.left.left.no (v.no Within.literal)).mono
    (by unfold prepareFee; omega)

theorem prepare_succ (skip : Bool) (cfg stack : T) (h a : ℕ) :
    Call (prepareCode skip) (askState cfg (h+1) a stack)
      (if skip ∧ a=1 then .pair .nil (.bit false) else .pair (request cfg (h+1) a) (.bit true))
      (prepareFee a) := by
  apply Call.body
  let e := TreeIO.frame (prepareBody skip) (askState cfg (h+1) a stack) .nil
  have hh : Within (.fst (.snd (.fst (.snd .arg)))) e (num (h+1)) 6 := Within.arg.right.left.right.left
  have v : Within (.snd (.snd (.fst (.snd .arg)))) e (num a) 6 := Within.arg.right.left.right.right
  have conf : Within (.mk (.fst .arg) (.snd (.fst (.snd .arg)))) e (request cfg (h+1) a) 9 :=
    Within.mk Within.arg.left Within.arg.right.left.right
  have ans := Within.mk conf (Within.literal (y:=T.bit true))
  have test := eq_apply v (Within.literal (y:=num 1))
  have hi : min a.size (1:ℕ).size≤a.size := min_le_left _ _
  cases skip with
  | false =>
    rw [ite_eq_right (by simp : ¬((false : Bool) ∧ a=1))]
    exact (Within.arg.right.left.left.no (hh.positive (by omega) ans)).mono (by unfold prepareFee; omega)
  | true =>
    by_cases eq : a=1
    · rw [decide_eq_true eq] at test
      rw [ite_eq_left ⟨rfl,eq⟩]
      exact (Within.arg.right.left.left.no (hh.positive (by omega) (test.yes Within.literal))).mono
        (by unfold prepareFee; omega)
    · rw [decide_eq_false eq] at test
      rw [ite_eq_right (fun h=>eq h.2)]
      exact (Within.arg.right.left.left.no (hh.positive (by omega) (test.no ans))).mono
        (by unfold prepareFee; omega)

end BitTape.Private.Forest
