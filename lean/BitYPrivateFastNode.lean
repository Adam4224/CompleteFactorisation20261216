module

public import BitYPrivateEllipticSchedule
public import BitYPreNodePrice
public import Batteries.Tactic.OpenPrivate
import all BitYPreNode

@[expose] public section

/-! A fast cofactor pays the exact dispatcher. Only the curves branch
schedules the elliptic lane, which preserves the returned suffix. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallFactorDispatcher (Outcome)
open SmallFactorStreamedTrials (Input ret transform thenRead)
open private curves_counted from BitYPreNode
open BitScreenArithmeticCursor (finishNode)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

noncomputable def fastNodeAfter : T :=
  let source := T.fst .outer
  let config := T.snd (.snd .outer)
  let n := T.fst source
  let y := T.fst (.snd source)
  let L := T.fst (.snd (.snd source))
  let B := T.fst config
  let tape := T.snd (.snd (.snd source))
  let test := T.snd config
  let run := T.app (.mk (.literal scheduledCode) test) (.mk (.mk n (.mk y (.mk L B))) tape)
  .branch (.snd (.snd (.snd (.fst .arg)))) (walkPack .arg tape) (.app (.lam finishCurves) run)

noncomputable def fastNode : T :=
  let prep := T.app (.app (.app (.app (.app YPrograms.code.SmallFactorLiteralPrepare.prepareWith
    YPrograms.code.NativeLiteralPrimeTest.test) (.literal .nil)) (.fst .arg)) (.literal (num 0))) (.literal .nil)
  .app (.lam fastNodeAfter) prep

noncomputable def fastNodePrice (s : FastArgs) (fee : ℕ) : ℕ :=
  prepareCost s.n 0+scheduledPrice s fee+150

private theorem transform_map {A B : Type*} (p : Input A) (f : A → B) (w : List Bool) :
    transform p f w = (p w).map (fun (x,t) => (f x,t)) := by
  cases h : p w <;> simp only [transform,thenRead,h,ret,Option.map_none,Option.map_some]

def fastPrepared (x : FastArgs) (test : ℕ → Bool) (pos : 0<x.n) :
    SmallFactorPreparation.Step x.n → Input (Outcome x.n)
  | .one h => ret (.one h)
  | .prime h => ret (.prime h)
  | .divide d => ret (.divide d)
  | .compress w => ret (.compress w)
  | .curves big _ =>
    letI : NeZero x.n := ⟨pos.ne'⟩
    transform (BitScreenArithmeticCursor.scheduledInput x.n test x.B x.y x.L) (finishNode big)

private theorem after_fast_counted (x : FastArgs) (test : ℕ → Bool) {fn : T} {fee : ℕ}
    (tests : ∀ r≤FastEllipticSchedule.width x.y+1, Call fn (num r) (.bit (test r)) fee)
    (pos : 0<x.n) (s : SmallFactorPreparation.Step x.n) (w : List Bool) :
    Within fastNodeAfter (.pair (prepareTree s) (.pair fastNodeAfter
      (.pair (nodeInput x.n x.y x.L w) (.pair fastNode (.pair (num x.B) fn)))))
      (nodeTree (fastPrepared x test pos s w)) (scheduledPrice x fee+130) := by
  let cfg := T.pair (num x.B) fn
  let old := T.pair (nodeInput x.n x.y x.L w) (.pair fastNode cfg)
  let v := prepareTree s
  let env := T.pair v (.pair fastNodeAfter old)
  have arg : Within .arg env v 2 := Within.arg
  have branch := arg.fst.snd.snd.snd
  have n : Within (.fst (.fst .outer)) env (num x.n) 5 := Within.outer.left.left
  have y : Within (.fst (.snd (.fst .outer))) env (num x.y) 6 := Within.outer.left.right.left
  have L : Within (.fst (.snd (.snd (.fst .outer)))) env (num x.L) 7 := Within.outer.left.right.right.left
  have tape : Within (.snd (.snd (.snd (.fst .outer)))) env (.bits w) 7 := Within.outer.left.right.right.right
  have B : Within (.fst (.snd (.snd .outer))) env (num x.B) 6 := Within.outer.right.right.left
  have f : Within (.snd (.snd (.snd .outer))) env fn 6 := Within.outer.right.right.right
  have easy {o : Outcome x.n} (enc : v=outcomeTree o) (tag : v.left.right.right.right=.nil) :
      Within fastNodeAfter env (nodeTree (some (o,w))) (scheduledPrice x fee+130) := by
    have a := arg
    rw [enc] at a
    have b := branch
    rw [tag] at b
    refine (Within.no b (walkPack_counted a tape)).mono ?_
    omega
  change Within fastNodeAfter env _ _
  cases s with
  | one h => exact easy rfl rfl
  | prime hp => exact easy rfl rfl
  | divide d => exact easy rfl rfl
  | compress p => exact easy rfl rfl
  | curves big comp =>
    letI : NeZero x.n := ⟨pos.ne'⟩
    have h : v.left.right.right.right = .pair .nil .nil := rfl
    rw [h] at branch
    have used := scheduled_counted x big test tests w
    have call := Within.app (Within.mk (Within.literal (y := scheduledCode)) f)
      (Within.mk (Within.mk n (Within.mk y (Within.mk L B))) tape) used
    let r := BitScreenArithmeticCursor.scheduledInput x.n test x.B x.y x.L w
    have done := curves_counted big r env
    have agrees : nodeTree ((r.map fun (hit,t) => (hit.elim (.exhausted big) Outcome.divide,t))) =
        nodeTree (fastPrepared x test pos (.curves big comp) w) := by
      change nodeTree (r.map fun (hit,t) => (hit.elim (.exhausted big) Outcome.divide,t)) =
        nodeTree (transform (BitScreenArithmeticCursor.scheduledInput x.n test x.B x.y x.L) (finishNode big) w)
      rw [transform_map]
      change _ = nodeTree (r.map fun (hit,t) => (finishNode big hit,t))
      cases r with
      | none => rfl
      | some p => obtain ⟨q,t⟩ := p; cases q <;> rfl
    rw [agrees] at done
    refine (Within.yes branch (Within.app Within.lam call done)).mono ?_
    omega

theorem fast_node_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (x : FastArgs) (test : ℕ → Bool) {fn : T} {fee : ℕ}
    (tests : ∀ r≤FastEllipticSchedule.width x.y+1, Call fn (num r) (.bit (test r)) fee)
    (pos : 0<x.n) (w : List Bool) :
    Call (.pair fastNode (.pair (num x.B) fn)) (nodeInput x.n x.y x.L w)
      (nodeTree (BitScreenArithmeticCursor.nodeInput rh grh test x.B x.y x.L x.n pos w))
      (fastNodePrice x fee) := by
  let env := T.pair (nodeInput x.n x.y x.L w) (.pair fastNode (.pair (num x.B) fn))
  have n : Within (.fst .arg) env (num x.n) 3 := Within.arg.left
  let step := SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
    (NativeLiteralPrimeTest.correct rh grh) x.n 0 pos
  have prep := prepare_counted rh grh pos n (Within.literal (y := num 0))
  have after := after_fast_counted x test tests pos step w
  have eq : fastPrepared x test pos step = BitScreenArithmeticCursor.nodeInput rh grh test x.B x.y x.L x.n pos := by
    unfold BitScreenArithmeticCursor.nodeInput
    dsimp only [step]
    cases SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
      (NativeLiteralPrimeTest.correct rh grh) x.n 0 pos <;> rfl
  rw [eq] at after
  refine ⟨fastNode,_,rfl,(Within.app Within.lam prep after).mono ?_⟩
  unfold fastNodePrice
  omega

end BitYPrivate
