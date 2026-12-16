module

public import BitTapeTreeLoop
public import BitYPreTrialPrice

@[expose] public section

/-! Local state of one curve scan. Serialize the two short coordinate
lists and discard compiler record tails, which need not be bounded. -/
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

def point (a : Pair n) := pairTree (denseTree a.u) (denseTree a.v)
def state (left l : ℕ) (f : Dense (ZMod n)) (a : Pair n) : T :=
  .pair (num left) (.pair (num l) (.pair (.pair (num n) (denseTree f)) (point a)))

theorem repr (a : Pair n) : PairRel n a (point a) :=
  ⟨dense_repr _,dense_repr _,trivial⟩

theorem width_bits (x : List Bool) : width (.bits x) ≤ 4*x.length+1 := by
  induction x with
  | nil => exact le_rfl
  | cons b x ih =>
    change width (.pair (.bit b) (.bits x)) ≤ _
    cases b <;> simp only [List.length_cons,T.bit,Bool.false_eq_true,ite_false,ite_true,
      TreeIO.pair_width,TreeIO.nil_width] <;> omega

theorem width_num (x : ℕ) : width (num x) ≤ 4*x.size+1 := by
  simpa [num] using width_bits (BitXHeap.encode x.size x)

theorem width_dense (pos : 0<n) (f : Dense (ZMod n)) :
    width (denseTree f) ≤ (4*n.size+2)*f.length+1 := by
  induction f with
  | nil => simp [denseTree]
  | cons a f ih =>
    change width (.pair (BitXCode.residue n a) (denseTree f)) ≤ _
    rw [residue_pos pos,TreeIO.pair_width,List.length_cons,Nat.mul_succ]
    have := width_num a.val
    have := residue_width pos a
    omega

theorem width_result (z : Option (SmallFactorBranch.Divisor n)) :
    width (reportedTree z) ≤ 4*n.size+3 := by
  cases z with
  | none => simp [reportedTree]
  | some d =>
    rw [reportedTree,TreeIO.pair_width,TreeIO.nil_width]
    have := Nat.size_le_size d.property.2.1.le
    have := width_num d.val
    omega

theorem width_state [NeZero n] [Fact (1<n)] [Fact p.Prime]
    (hp : p∣n) (fs : f.length≤7) (valid : SmallPoint hp f a) (lim : l+left≤cap) :
    width (state left l f a) ≤ 60*(n.size+cap.size+1) := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne n)
  have hf := (width_dense pos f).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ fs) _)
  have hu := (width_dense pos a.u).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ valid.2.1) _)
  have hv := (width_dense pos a.v).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ valid.2.2) _)
  have := Nat.size_le_size (show l≤cap by omega)
  have := Nat.size_le_size (show left≤cap by omega)
  have := width_num l
  have := width_num left
  have := width_num n
  simp only [state,point,pairTree,TreeIO.pair_width,TreeIO.nil_width]
  omega

end BitTape.Genus
#print axioms BitTape.Genus.width_state
