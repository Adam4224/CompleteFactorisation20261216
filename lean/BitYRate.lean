module

public import BitYVisits
public import BitYWork

@[expose] public section

/-! A numerical statement about a single deterministic computation, with
no comparison cutoff in its environment. Arbitrary polynomial factors
can be left outside the smaller allowance. -/
noncomputable section
namespace BitYRate
open BitXCode BitXHeap BitYVisits BitYCutoff BitYWork
open BitXCursor.Heap (inputCode outputCode)
open PrintedDovetailRound (Factor)
open LateAuxiliarySchedule (epsilon)
open PrintedScheduleCoefficient (pivot)
open LatePrivateCutoffs (units units_limit)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open IntegerInputScales Filter Real
open scoped Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

def h (k N : ℕ) := units (pivotQ k + eQ k / 8) N
theorem h_pos (k N : ℕ) : 0 < h k N := Nat.pow_pos (by decide)

variable {p : T} {k N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

theorem h_limit (late : 15 ≤ k) :
    Tendsto (fun N => log (h k N:ℝ) / H N) atTop (𝓝 (pivot k + epsilon k/8)) := by
  have val : ((pivotQ k + eQ k / 8:ℚ):ℝ) = pivot k + epsilon k/8 := by
    push_cast
    rw [pivot_value,e_value]
  rw [← val]
  apply units_limit
  rw [val]
  exact add_pos_of_nonneg_of_pos (pivot_nonneg late) (div_pos (e_pos k) (by norm_num))

theorem slack (late : 15 ≤ k) (A m : ℕ) :
    ∀ᶠ N : ℕ in atTop, 10*(A*(1+N.size)^m*(1+h k N)) + N.size + 4 ≤ g k N := by
  let c := pivot k + 3 * epsilon k / 16
  have lo : pivot k + epsilon k/8 < c := by dsimp [c]; linarith [e_pos k]
  have hi : c < pivot k + epsilon k/4 := by dsimp [c]; linarith [e_pos k]
  filter_upwards [poly_upper (h_pos k) (h_limit late) lo (10*A+4) (m+1),
    lower (g_pos k) (g_limit late) hi] with N a b
  have cap := Nat.cast_le (α:=ℝ) |>.mp (a.trans b)
  apply le_trans _ cap
  rw [add_mul,add_mul]
  have grow : (1+N.size)^m ≤ (1+N.size)^(m+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hw : (1+N.size) ≤ (1+N.size)^(m+1) := Nat.le_self_pow (by omega) _
  have left := Nat.mul_le_mul_right (1+h k N) (Nat.mul_le_mul_left (10*A) grow)
  have right := Nat.le_mul_of_pos_right (4*(1+N.size)^(m+1)) (by omega : 0 < 1+h k N)
  rw [Nat.mul_assoc 10 A,Nat.mul_assoc 10] at left
  omega

def ticks (p : T) (k N : ℕ) (w : Word) := visits p (inputCode N k w)

/-- Correctness is separate from time. This is applied to the long
comparison words before locality transports the count to a paid batch. -/
def Correct (p : T) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∀ k N w, Eval p (inputCode N k w)
    (outputCode ((BitXUncut.run k N rh grh w).map (fun a => a.1.map Subtype.val)))

def Wins (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (w : Word) : Prop :=
  ∃ (d : Factor N) (t : Word), BitXUncut.run k N rh grh w = some (some d,t) ∧
    (BitInput.admissible N ∨ ∃ pos : 0 < N, BitDirectJoinedPaidAttempt.pre rh grh N pos w = some (some d,t))

def Rate (p : T) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∃ A m : ℕ, ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
    ∃ D : ℕ, ∀ w : Word, D ≤ w.length → Wins k N rh grh w →
      ticks p k N w ≤ A*(1+N.size)^m*(1+h k N)

theorem budget (late : 15 ≤ k) (ok : Correct p rh grh) (rate : Rate p k rh grh) :
    Budget p k rh grh := by
  obtain ⟨A,m,rate⟩ := rate
  filter_upwards [rate,slack late A m] with N estimate space
  intro test
  obtain ⟨D,pay⟩ := estimate test
  have use (w : Word) (d : Factor N) (t : Word) (long : D ≤ w.length)
      (run : BitXUncut.run k N rh grh w = some (some d,t))
      (credit : BitInput.admissible N ∨ ∃ pos : 0 < N,
        BitDirectJoinedPaidAttempt.pre rh grh N pos w = some (some d,t)) :
      ∃ n, 10*n+d.val.size+4 ≤ g k N ∧
        Tree.Counted p (inputCode N k w) (outputCode (some (some d.val))) n := by
    have bound := pay w long ⟨d,t,run,credit⟩
    have small := Nat.size_le_size d.property.2.1.le
    have path := ok k N w
    rw [run] at path
    exact ⟨ticks p k N w,by omega,reached path⟩
  constructor
  · intro good big env pool
    refine ⟨D,fun w d t long win => use w d t long ?_ (.inl good)⟩
    rwa [BitXUncut.run_eq k N rh grh big env pool 0 0]
  · intro _ pos
    refine ⟨D,fun w d t long win => use w d t long ?_ (.inr ⟨pos,win⟩)⟩
    rw [BitDirectJoinedPaidAttempt.pre_eq] at win
    exact BitXUncut.preliminary k N rh grh pos win

end BitYRate

#print axioms BitYRate.budget
