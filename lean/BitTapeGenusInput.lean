module

public import BitTapeGenusStart
public import BitYPreTuple

@[expose] public section

noncomputable section
namespace BitTape.Genus
open BitXCode (T num succCode sizeCode)
open BitYCost (Call Within)
open BitYPre
open TreeIO (frame width)
open BitCantorDenseSetup (setup Prepared)
open BitCantorDenseTrial (reported)
open GuardedCantorArithmetic (Result)
open GenusTwoCompositeDraw (Bits fromBits inRange)
open SmallFactorStreamedTrials (tuple digitInput)
open scoped Classical
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
variable {n z : ℕ}

def input (n z : ℕ) (w : List Bool) := T.pair (.pair (num n) (num z)) (.bits w)

def entryBody : T :=
  let k := T.app sizeCode (.fst (.fst .arg))
  let read := T.app (.mk (.literal tupleLoop) k) (.mk (.literal (num 8)) (.snd .arg))
  .app (.mk (.literal packetBody) (.fst .arg)) (.fst (.fst read))

def entry := T.pair entryBody .nil
def entryPrice (n z : ℕ) := tuplePrice n.size 8+38*n.size+startCost n z+80

theorem prepare (big : 1<n) {b : Bits n} {w t : List Bool}
    (h : tuple (digitInput n.size) 8 w=some (b,t)) :
    Call entry (input n z w) (resultCode (start z b)) (entryPrice n z) := by
  let env := T.pair (input n z w) entry
  have param : Within (.fst .arg) env (.pair (num n) (num z)) 3 := Within.arg.left
  have dig : Within (.snd .arg) env (.bits w) 3 := Within.arg.right
  have read := Within.app (Within.mk (Within.literal (y:=tupleLoop)) (size_apply param.left))
    (Within.mk (Within.literal (y:=num 8)) dig) (tuple_loop_counted n.size 8 w)
  rw [h] at read
  refine ⟨entryBody,.nil,rfl,(Within.app (Within.mk Within.literal param) read.left.left
    (packet big b)).mono ?_⟩
  unfold entryPrice
  omega

def answer (pos : 0<n) (big : 1<n) (z : ℕ) (b : Bits n) :=
  reportedTree (BitCantorBudgetedTrial.execute n z pos big b)

theorem finish (pos : 0<n) (big : 1<n) (b : Bits n) (z : ℕ) :
    width (start z b).1 ≤ 60*(n.size+(z+1).size+1) ∧
    program.Exec (TreeIO.state (start z b).1 (start z b).2)
      (TreeIO.state (answer pos big z b) false) (ticks n (z+1) (z+1)) := by
  letI : NeZero n := ⟨pos.ne'⟩
  letI : Fact (1<n) := ⟨big⟩
  have stop (r : Option (SmallFactorBranch.Divisor n)) :
      width (reportedTree r) ≤ 60*(n.size+(z+1).size+1) ∧
      program.Exec (TreeIO.state (reportedTree r) false)
        (TreeIO.state (reportedTree r) false) (ticks n (z+1) (z+1)) := by
    refine ⟨by have := width_result r;omega, (Block.exit (TreeIO.body code) (i:=.second)
      (m:=TreeIO.state (reportedTree r) false) rfl).mono ?_⟩
    unfold ticks
    omega
  unfold answer start
  rw [checked_trial_value]
  by_cases e : inRange b
  · simp only [ite_eq_left e]
    cases h : setup (fromBits b) with
    | invalid => exact stop none
    | factor d => exact stop (reported n (Result.factor d : Result (Prepared n)))
    | ok v =>
      obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
      letI : Fact p.Prime := ⟨hp⟩
      obtain ⟨fs,fm,fd,g⟩ := setup_small div h
      have le : 0+(z+1)≤z+1 := by omega
      exact ⟨width_state div fs g le,exec div fs fm fd g le⟩
  · simp only [ite_eq_right e]
    exact stop none

end BitTape.Genus
#print axioms BitTape.Genus.prepare
#print axioms BitTape.Genus.finish
