module

public import BitTapeGenusStep

@[expose] public section

/-! The tape routine returns the reported divisor or an empty result.
Neither the number of visited stages nor the modulus is in the control. -/
noncomputable section
namespace BitTape.Genus
open BitXCode (T num RL RZ)
open BitYCost (Within Call)
open BitYPre
open BitCantorDenseCoefficients (Dense poly)
open BitCantorDenseStep (Pair)
open GuardedCantorArithmetic (Result)
open BitCantorDenseTrial (reported)
open BitCantorStageCursor (advance scan)
open TreeIO (width frame)
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
variable {n p cap left l : ℕ} {f : Dense (ZMod n)} {a : Pair n}

def room (n cap : ℕ) := 120*(n.size+cap.size+1)+price n cap

def result (left l : ℕ) (f : Dense (ZMod n)) (a : Pair n) :=
  reportedTree (reported n (scan f left l a))

theorem path [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n) (fs : f.length≤7)
    (fm : (poly f).Monic) (fd : (poly f).natDegree=5) (valid : SmallPoint hp f a)
    (lim : l+left≤cap) :
    TreeIO.Path code (room n cap) (state left l f a) (result left l f a) (left+1) := by
  induction left generalizing l a with
  | zero =>
    have r : Within (.fst .arg) (.pair (state 0 l f a) code) (num 0) 3 := Within.arg.left
    rw [BitXCode.num_zero] at r
    have c : Call code (state 0 l f a) (.pair .nil (.bit false)) 5 :=
      ⟨step,.nil,rfl,Within.no r Within.literal⟩
    refine TreeIO.Path.last c ?_ (Nat.succ_pos _)
    rw [show result 0 l f a=.nil by rfl,TreeIO.nil_width]
    unfold room price
    have := width_state hp fs valid lim
    omega
  | succ left ih =>
    have h := round hp fs fm fd valid lim
    have w := width_state hp fs valid lim
    unfold result
    rw [scan]
    cases e : advance f l a <;> rw [e] at h
    case invalid =>
      have u := width_result (reported n (Result.invalid : Result (Pair n)))
      refine TreeIO.Path.last h ?_ (Nat.succ_pos _)
      unfold room
      simp only [Result.bind]
      omega
    case factor d =>
      have u := width_result (reported n (Result.factor d : Result (Pair n)))
      refine TreeIO.Path.last h ?_ (Nat.succ_pos _)
      unfold room
      simp only [Result.bind]
      omega
    case ok b =>
      have v := stage_small hp fm fd valid l e
      have cut : l+1+left≤cap := by omega
      refine TreeIO.Path.next h ?_ (ih v cut)
      unfold room
      have := width_state hp fs v cut
      omega

def program := TreeIO.loop code
def ticks (n cap left : ℕ) := (left+1)*TreeIO.fee code (room n cap)+1

theorem exec [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n) (fs : f.length≤7)
    (fm : (poly f).Monic) (fd : (poly f).natDegree=5) (valid : SmallPoint hp f a)
    (lim : l+left≤cap) : program.Exec (TreeIO.state (state left l f a) true)
      (TreeIO.state (result left l f a) false) (ticks n cap left) :=
  TreeIO.pay (path hp fs fm fd valid lim)

end BitTape.Genus
#print axioms BitTape.Genus.exec
