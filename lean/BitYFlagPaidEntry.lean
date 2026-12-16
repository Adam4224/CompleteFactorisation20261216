module

public import BitYFlagPaidFinish
public import BitYReadWord
import all BitCantorPaidTreeBound

@[expose] public section

/-! Curried entry at the emitted auxiliary report. The power guard
precedes any work on the split tree, even a finite word test. -/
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
open BitAuxiliaryPaidReport (report)
open FifthPrintedGateWiring (Report)
open BitYArithmetic (powCost)

def entry : T :=
  let n := T.fst .arg
  let rest := T.snd .arg
  let fee := T.fst rest
  let y := T.fst (.snd rest)
  let a := T.fst (.snd (.snd rest))
  let tape := T.snd (.snd (.snd rest))
  let quiet := T.mk fee (walkPack (.literal (.pair .nil (.pair .nil .nil))) tape)
  let limit := T.app (.app powCode n) (.literal (num 3))
  let fits := T.app (.app leCode a) limit
  let schedule := T.app (.lam (BitYSeed.body tree_schedule_fast)) (.mk y (.app sizeCode n))
  let tree := T.app (.mk (.literal kernel) schedule) (.mk limit (.mk a tape))
  let done := T.app (.mk (.literal finish) (.mk fee y)) tree
  .branch a quiet (.branch fits quiet done)

def input (N fee y a : ℕ) (w : List Bool) :=
  T.pair (num N) (.pair (num fee) (.pair (num y) (.pair (num a) (.bits w))))

def price (N fee y F : ℕ) :=
  let A := N^3
  2*powCost N 3 + 38*A.size + 40*N.size +
    (y.size+N.size.size+2)^BitYSeed.exp tree_schedule_fast +
    potential A*F + finishCost fee A (reserve A y N.size) + 500

def Room (N y F : ℕ) := ∀ b≤N^3, cost b y N.size (N^3) (N^3)≤F

theorem entry_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N fee y a : ℕ) {F : ℕ} (h : Room N y F) (w : List Bool) (ρ : T) :
    let q := report rh grh fee N y a w
    ∃ v, Within entry (.pair (input N fee y a w) ρ) (.pair (num q.1) v)
      (price N fee y F) ∧ RRead RReport q.2 v := by
  let env := T.pair (input N fee y a w) ρ
  have n : Within (.fst .arg) env (num N) 3 := Within.arg.left
  have f : Within (.fst (.snd .arg)) env (num fee) 4 := Within.arg.right.left
  have z : Within (.fst (.snd (.snd .arg))) env (num y) 5 := Within.arg.right.right.left
  have x : Within (.fst (.snd (.snd (.snd .arg)))) env (num a) 6 := Within.arg.right.right.right.left
  have bits : Within (.snd (.snd (.snd (.snd .arg)))) env (.bits w) 6 := Within.arg.right.right.right.right
  have quiet := Within.mk f (walkPack_counted
    (Within.literal (y:=.pair .nil (.pair .nil .nil))) bits)
  have cube := pow_apply n (Within.literal (y:=num 3))
  have fit := le_apply x cube
  have small := min_le_right a.size (N^3).size
  dsimp only [report]
  by_cases pos : 0<a
  · by_cases good : a≤N^3
    · rw [dite_eq_left ⟨pos,good⟩]
      rw [decide_eq_true good] at fit
      have schedule := Within.app Within.lam (Within.mk z (size_apply n))
        (BitYSeed.priced tree_schedule_fast (y,N.size) (.pair (BitYSeed.body tree_schedule_fast) env))
      have step := Within.app (Within.mk (Within.literal (y:=kernel)) schedule)
        (Within.mk cube (Within.mk x bits))
        (walk_counted rh grh (A:=N^3) (H:=N^3) y N.size h (N^3) a le_rfl good pos w)
      obtain ⟨v,run,rep⟩ := finish_counted fee y _
        (reserve_bound rh grh y N.size (N^3) good pos w) (reached rh grh y N.size (N^3) a pos w)
      have call := Within.app (Within.mk (Within.literal (y:=finish)) (Within.mk f z)) step run
      refine ⟨v,(Within.positive x pos (Within.yes fit call)).mono ?_,rep⟩
      have monotone : potential a≤potential (N^3) := max_le_max le_rfl
        (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.log_mono_right good)) _)
      have mult := Nat.mul_le_mul_right F monotone
      have more : extractUnit a.size≤extractUnit (N^3).size := by
        have := Nat.size_le_size good
        unfold extractUnit BitYArithmetic.powStepCost
        gcongr
      have lim := Nat.mul_le_mul monotone more
      unfold price
      dsimp only [scheduleWidth,finishCost]
      omega
    · rw [dite_eq_right (by omega)]
      rw [decide_eq_false good] at fit
      refine ⟨_,(Within.positive x pos (Within.no fit quiet)).mono ?_,⟨_,rfl,_,_,rfl,
        ⟨rfl,rfl,trivial⟩,bool_bits w⟩⟩
      unfold price
      dsimp only
      omega
  · rw [dite_eq_right (by omega)]
    rw [Nat.eq_zero_of_not_pos pos,num_zero] at x
    refine ⟨_,(Within.no x quiet).mono ?_,⟨_,rfl,_,_,rfl,⟨rfl,rfl,trivial⟩,bool_bits w⟩⟩
    unfold price
    dsimp only
    omega

end BitYFlagPaid
set_option linter.hashCommand false in
#print axioms BitYFlagPaid.entry_counted
