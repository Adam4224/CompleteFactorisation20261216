module

public import BitYPreCantorPrice
public import BitYPreAddAdapter
public import BitYPreScalarCost
public import BitYPreSmallEval

@[expose] public section

/-! A visit bound for a reached stage of the emitted trial. In particular,
the stage scalar and curve addition code run only when the stage passes. -/
noncomputable section
namespace BitYPre

set_option maxRecDepth 12000

open BitXCode BitYCost GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseStep (Pair addPoint)
open BitYArithmetic (primePrice)

private abbrev stageFrame (x b ρ : T) : T := .pair x (.pair b ρ)

theorem bool_eq_counted {A B ρ : T} {a b : Bool} {i j : ℕ}
    (l : Within A ρ (.bit a) i) (r : Within B ρ (.bit b) j) :
    Within (.app (.app YPrograms.code.instDecidableEqBool A) B) ρ (.bit (a==b)) (i+j+130) := by
  let p := T.app (.app YPrograms.code.instDecidableEqBool (.literal (.bit a))) (.literal (.bit b))
  let fee := ((smallEval 100 p .nil).getD (.nil,0)).2
  have value : smallEval 100 p ρ = some (.bit (a==b),fee) := by cases a <;> cases b <;> rfl
  have bound : fee≤130 := by cases a <;> cases b <;> decide
  exact (replace_two_literals l r (smallEval_counted value)).mono (by omega)

def advanceCost (n l prepare add : ℕ) : ℕ :=
  primePrice l.size+scalarCost n.size+prepare+identityCost n 8+(2*n.size+6)*(2*add+85)+400

noncomputable def stageAdvanceBody (add : T) : T :=
  let test := T.app (.app YPrograms.code.instDecidableEqBool (.app passesCode (index 1))) (.literal (.bit true))
  let old := T.mk (.literal (.tag 0)) (.mk (index 0) (.literal .nil))
  let next := T.app (.app (.app (.app (scalarCode add) (index 3)) (index 2)) (index 0))
    (.app (.app YPrograms.code.BitCantorStageCursor.scalar (index 3)) (index 1))
  .branch test old next

noncomputable def stageAdvanceCode (add : T) : T :=
  .lam (.lam (.lam (.lam (stageAdvanceBody add))))

theorem advance_program_counted {add N F L A ρ fTree aTree : T} {n l i j u v m c : ℕ}
    {f : Dense (ZMod n)} {a : Pair n} {well : Pair n → Prop}
    (hn : Within N ρ (num n) i) (hf : Within F ρ fTree j) (hl : Within L ρ (num l) u)
    (ha : Within A ρ aTree v) (repa : PairRel n a aTree)
    (pos : 0<n) (valid : well a) (unit : well (BitCantorDenseScalar.identity n))
    (closed : AdditionClosed (addPoint f) well)
    (operations : AddPointPriced add n f fTree well m c) :
    ∃ y, Within (.app (.app (.app (.app (stageAdvanceCode add) N) F) L) A) ρ y
      (i+j+u+v+advanceCost n l m c) ∧ RResult (PairRel n) (BitCantorStageCursor.advance f l a) y := by
  let test := T.app (.app YPrograms.code.instDecidableEqBool (.app passesCode (index 1))) (.literal (.bit true))
  let old := T.mk (.literal (.tag 0)) (.mk (index 0) (.literal .nil))
  let advance := T.app (.app (.app (.app (scalarCode add) (index 3)) (index 2)) (index 0))
    (.app (.app YPrograms.code.BitCantorStageCursor.scalar (index 3)) (index 1))
  let body := T.branch test old advance
  let env := stageFrame aTree body (stageFrame (num l) (.lam body) (stageFrame fTree (.lam (.lam body))
    (stageFrame (num n) (.lam (.lam (.lam body))) ρ)))
  have number : Within (index 3) env (num n) 8 := indexed 3 rfl
  have coeffs : Within (index 2) env fTree 6 := indexed 2 rfl
  have cand : Within (index 1) env (num l) 4 := indexed 1 rfl
  have point : Within (index 0) env aTree 2 := indexed 0 rfl
  have testPrice : Within test env (.bit (SmallFactorLiteralStages.passes l)) (primePrice l.size+265) := by
    have cmp := bool_eq_counted (passes_counted cand) (Within.literal (y := .bit true))
    cases b : SmallFactorLiteralStages.passes l <;> rw [b] at cmp <;> exact cmp.mono (by omega)
  suffices h : ∃ y, Within body env y (advanceCost n l m c-8) ∧
      RResult (PairRel n) (BitCantorStageCursor.advance f l a) y by
    obtain ⟨y,run,spec⟩ := h
    refine ⟨y,?_,spec⟩
    change Within (.app (.app (.app (.app (.lam (.lam (.lam (.lam body)))) N) F) L) A) ρ _ _
    exact (Within.app (Within.app (Within.app (Within.app Within.lam hn Within.lam) hf Within.lam) hl Within.lam)
      ha run).mono (by unfold advanceCost; omega)
  cases checked : SmallFactorLiteralStages.passes l with
  | false =>
    have same : Within old env (.pair (.tag 0) (.pair aTree .nil)) 6 :=
      Within.mk Within.literal (Within.mk point Within.literal)
    have showResult : BitCantorStageCursor.advance f l a = .ok a := by
      simp only [BitCantorStageCursor.advance,checked,Bool.false_eq_true,ite_false]
    rw [showResult]
    rw [checked] at testPrice
    exact ⟨_,(Within.no testPrice same).mono (by unfold advanceCost; omega),⟨rfl,repa,trivial⟩⟩
  | true =>
    rw [checked] at testPrice
    have sl := scalar_counted pos (le_refl n.size) number cand
    obtain ⟨y,run,spec⟩ := scalar_call_priced number coeffs point sl repa pos valid unit closed operations
    have sz : (BitCantorStageCursor.scalar n l).size≤2*n.size+6 := (scalar_width pos l).trans (by omega)
    have le : (BitCantorStageCursor.scalar n l).size*(2*c+85) ≤ (2*n.size+6)*(2*c+85) := Nat.mul_le_mul_right _ sz
    simp only [BitCantorStageCursor.advance,checked,ite_true]
    exact ⟨y,(Within.yes testPrice run).mono (by unfold advanceCost scalarLoopCost; omega),spec⟩

theorem advance_counted {N F L A ρ fTree aTree : T} {n l i j u v m c : ℕ}
    {f : Dense (ZMod n)} {a : Pair n} {well : Pair n → Prop}
    (hn : Within N ρ (num n) i) (hf : Within F ρ fTree j) (hl : Within L ρ (num l) u)
    (ha : Within A ρ aTree v) (repa : PairRel n a aTree)
    (pos : 0<n) (valid : well a) (unit : well (BitCantorDenseScalar.identity n))
    (closed : AdditionClosed (addPoint f) well)
    (operations : AddPointPriced curveAddCode n f fTree well m c) :
    ∃ y, Within (.app (.app (.app (.app YPrograms.code.BitCantorStageCursor.advance N) F) L) A) ρ y
      (i+j+u+v+advanceCost n l m c) ∧ RResult (PairRel n) (BitCantorStageCursor.advance f l a) y :=
  advance_program_counted hn hf hl ha repa pos valid unit closed operations

end BitYPre
