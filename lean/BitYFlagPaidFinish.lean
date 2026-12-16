module

public import BitYFlagPaidWalk
public import BitYPrivateExtractAdapter
public import BitYPrivateExtractPrice
public import BitYPublicData
import all BitCantorPaidTreeBound

@[expose] public section

/-! Project just the factors of a reached split tree. The original
enumeration and the input suffix both survive unchanged. -/
noncomputable section
namespace BitYFlagPaid
open BitXCode BitYCost BitYPre BitYPrivate
open BitCantorPaidTree (Receipt Kids after consume walk atNode)
open SmallFactorDispatcher (Outcome checkedPrime divideFacts joined powered)
open BitCantorPaidTreeBound (potential)
open GuardedCantorRecognition (cutoff cutoffBits)
open private split_room power_room positive node_mono after_bound from BitCantorPaidTreeBound
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option autoImplicit false

open BitYPublic (RRead RPair)
open BitAuxiliaryPaidReport (factors factors_value)
open FifthPrintedGateWiring (Report)

abbrev RReport : Rel Report := fun z =>
  more (RL RPair z.factors) (more (RO RN z.gcdInput) (fun _ => True))

def readReport (y : ℕ) {a : ℕ} (r : Result a) : Option (Report × List Bool) :=
  r.out.map fun (t,w) => (⟨factors y t,none⟩,w)

def finish : T :=
  let tree := T.fst (.fst (.snd .arg))
  let tail := T.snd (.fst (.snd .arg))
  let found := T.fst (.app (.mk (.literal extractBody) (.snd .outer)) tree)
  let out := walkPack (.mk found (.literal (.pair .nil .nil))) tail
  .mk (.app (.app addCode (.fst .outer)) (.fst .arg))
    (.branch (.snd .arg) (.literal .nil) out)

def finishCost (fee a W : ℕ) :=
  15*fee.size+64*W+potential a*extractUnit a.size+120

theorem finish_counted (fee y : ℕ) {a W : ℕ} (r : Result a) (paid : r.paid.size≤W)
    (shape : ∀ t tail, r.out=some (t,tail) → ReachedTree t) :
    ∃ v, Within finish (.pair (encode r) (.pair finish (.pair (num fee) (num y))))
      (.pair (num (fee+r.paid)) v) (finishCost fee a W) ∧ RRead RReport (readReport y r) v := by
  let env := T.pair (encode r) (.pair finish (.pair (num fee) (num y)))
  have c : Within (.fst .outer) env (num fee) 4 := Within.outer.left
  have n : Within (.fst .arg) env (num r.paid) 3 := Within.arg.left
  have z : Within (.snd .outer) env (num y) 4 := Within.outer.right
  have tape : Within (.snd .arg) env (treeTape r.out) 3 := Within.arg.right
  have add := add_apply c n
  unfold readReport
  cases eq : r.out with
  | none =>
    rw [eq] at tape
    exact ⟨_,(Within.mk add (Within.no tape Within.literal)).mono
      (by unfold finishCost; omega),rfl⟩
  | some v =>
    obtain ⟨t,w⟩ := v
    rw [eq] at tape
    have data := Within.app (Within.mk (Within.literal (y:=extractBody)) z)
      tape.left.left (extract_reached_counted (y:=y) (shape t w eq))
    have out := walkPack_counted (Within.mk data.left
      (Within.literal (y:=.pair .nil .nil))) tape.left.right
    refine ⟨_,(Within.mk add (Within.yes tape out)).mono (by unfold finishCost; omega),?_⟩
    simp only [Option.map_some,factors_value]
    exact ⟨_,rfl,_,_,rfl,⟨factors_repr _,rfl,trivial⟩,bool_bits w⟩

theorem reached (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (y L h a : ℕ) (pos : 0<a) (w : List Bool) (t : SmallPart.Tree a) (tail : List Bool)
    (eq : (walk rh grh y L h a pos w).out=some (t,tail)) : ReachedTree t := by
  apply genus_reached rh grh BitCantorBudgetedTrial.execute y L h a pos w t tail
  rw [BitScreenArithmeticGenusPrefix.run_agrees rh grh _ (BitCantorBudgetedTrial.exact_trial rh grh)]
  rw [BitCantorPaidTree.walk_eq] at eq
  exact eq

end BitYFlagPaid
set_option linter.hashCommand false in
#print axioms BitYFlagPaid.finish_counted
