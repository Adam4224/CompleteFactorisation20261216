module

public import SmallFactorStreamedWalk

@[expose] public section

/-! Astra 6.2. The sequential genus prefix closely follows the actual
literal gate. Its one supplied computation is the guarded polynomial
trial on the current eight-word tuple. -/
namespace BitScreenArithmeticGenusPrefix
open SmallFactorStreamedTrials GuardedCantorRecognition SmallFactorDispatcher
set_option maxHeartbeats 450000
set_option maxRecDepth 3200

abbrev Trial := (a z : ℕ)→0<a→1<a→GenusTwoCompositeDraw.Bits a→Option (SmallFactorBranch.Divisor a)

def ExactTrial (tn : Trial) : Prop :=
  ∀ a z (pos : 0<a) (big : 1<a) (bits : GenusTwoCompositeDraw.Bits a),
    letI : NeZero a := ⟨pos.ne'⟩
    letI : Fact (1<a) := ⟨big⟩
    tn a z pos big bits=SmallFactorBranch.checked a z bits

def node (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tn : Trial)
    (a y L : ℕ) (pos : 0<a) : Input (Outcome a) :=
  match SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
      (NativeLiteralPrimeTest.correct rh grh) a (cutoff y) pos with
  | .one eq => SmallFactorStreamedWalk.skip a y L (.one eq)
  | .prime hp => SmallFactorStreamedWalk.skip a y L (.prime hp)
  | .divide d => SmallFactorStreamedWalk.skip a y L (.divide d)
  | .compress q => SmallFactorStreamedWalk.skip a y L (.compress q)
  | .curves big _ =>
    transform (scan (tuple (digitInput a.size) 8) (tn a (cutoff y) pos big)
      (SmallPart.trials (cutoffBits y) L) none)
      (fun r=>match r with | some d=>Outcome.divide d | none=>Outcome.exhausted big)

theorem node_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tn : Trial)
    (law : ExactTrial tn) (a y L : ℕ) (pos : 0<a) :
    node rh grh tn a y L pos=SmallFactorStreamedWalk.node rh grh a y L pos := by
  unfold node SmallFactorStreamedWalk.node
  cases SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
      (NativeLiteralPrimeTest.correct rh grh) a (cutoff y) pos with
  | one eq => rfl
  | prime hp => rfl
  | divide d => rfl
  | compress q => rfl
  | curves big comp =>
    letI : NeZero a := ⟨pos.ne'⟩
    letI : Fact (1<a) := ⟨big⟩
    have agreed : tn a (cutoff y) pos big=SmallFactorBranch.checked a (cutoff y) :=
      funext (law a (cutoff y) pos big)
    dsimp only
    rw [agreed,physical]
    rfl

def run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tn : Trial) (y L : ℕ) :
    (h a : ℕ)→0<a→Input (SmallPart.Tree a)
  | 0,a,pos => ret (leaf a pos)
  | h+1,a,pos =>
    if one : a=1 then ret (one ▸ SmallPart.Tree.one)
    else thenRead (node rh grh tn a y L pos)
      (SmallFactorStreamedWalk.afterInput (run rh grh tn y L h))

theorem run_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tn : Trial)
    (law : ExactTrial tn) (y L h a : ℕ) (pos : 0<a) :
    run rh grh tn y L h a pos=SmallFactorStreamedWalk.execute rh grh y L h a pos := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    have child : run rh grh tn y L h=SmallFactorStreamedWalk.execute rh grh y L h := by
      funext a pos
      exact ih a pos
    simp only [run,SmallFactorStreamedWalk.execute,node_agrees rh grh tn law,child]

end BitScreenArithmeticGenusPrefix

set_option linter.hashCommand false in
#print axioms BitScreenArithmeticGenusPrefix.node_agrees
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticGenusPrefix.run_agrees
