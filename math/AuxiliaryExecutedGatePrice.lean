module

public import MainExecutedRationalGate
public import MainInternalChildWork

@[expose] public section

/-! Astra 6.2. Keep the all-input confidence before weakening it to a
local counter price. The actual auxiliary child list spends its own
fresh block. -/
noncomputable section
namespace AuxiliaryExecutedGatePrice
open Filter Finset FifthPrintedGateWiring MainInternalChildLoop
open scoped Classical Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 3600000

abbrev Coins (N y : ℕ) := MainExecutedRationalGate.Tape N y

def report (N y a : ℕ) (g : Coins N y) : Report :=
  (MainExecutedRationalGate.report N y a g).report y

theorem noGlobal (N y a : ℕ) (g : Coins N y) : globalFactor N (report N y a g)=none := by
  unfold report MainExecutedRationalGate.report
  split <;> rfl

theorem raw (rh : RiemannHypothesis) (lpp : GuardedCantorRecognition.PublishedFibres) :
    ∀ᶠ y : ℕ in atTop,∀ N a : ℕ,0<a → a≤N^3 →
    2^(128*N.size)*(incompleteTrees N y (MainExecutedRationalGate.report N y a)).card≤
      (2*a.size)*Fintype.card (Coins N y) := by
  filter_upwards [SmallFactorTreeGuarantee.allInputs rh lpp] with y strong
  intro N a ha cap
  rw [MainExecutedRationalGate.reportCount N y a ha cap]
  exact strong (N^3) a N.size ha cap

private theorem bitsLe {N a : ℕ} (cap : a≤N^3) : a.size≤3*N.size := by
  apply Nat.size_le.mpr
  have upper := Nat.pow_lt_pow_left (Nat.lt_size_self N) (by decide : (3:ℕ)≠0)
  rw [←pow_mul,Nat.mul_comm N.size 3] at upper
  exact cap.trans_lt upper

theorem misses32 (rh : RiemannHypothesis) (lpp : GuardedCantorRecognition.PublishedFibres) :
    ∀ᶠ y : ℕ in atTop,∀ N a : ℕ,0<N → 0<a → a≤N^3 → SmoothIntervals.smooth y a →
      32*(misses N y a (report N y a)).card≤Fintype.card (Coins N y) := by
  filter_upwards [raw rh lpp] with y price
  intro N a n ha cap sm
  have miss := missesFromTrees N y (MainExecutedRationalGate.report N y a) sm
  have events : 2^(128*N.size)*(misses N y a (report N y a)).card ≤
      (2*a.size)*Fintype.card (Coins N y) :=
    (Nat.mul_le_mul_left _ miss).trans (price N a ha cap)
  have ns := Nat.size_pos.mpr n
  have cut : N.size+8≤128*N.size := by omega
  have priceBits : 32*(2*a.size)≤2^(128*N.size) := calc
    _ ≤ 256*N.size := by have := bitsLe cap; omega
    _ ≤ 256*2^N.size := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := N.size)).le
    _ = 2^(N.size+8) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) cut
  have full := (Nat.mul_le_mul_right (misses N y a (report N y a)).card priceBits).trans events
  rw [show ∀k : ℕ,32*(2*a.size)*k=(2*a.size)*(32*k) by intro k; ring] at full
  exact Nat.le_of_mul_le_mul_left full (Nat.mul_pos (by decide) (Nat.size_pos.mpr ha))

theorem orderedSmall {N base Y a : ℕ} {bad : ℤ} {fs : SmallPart.Factors}
    (b : 8≤base) (h : accepts Y a fs) (cap : a≤N^3) :
    (ordered base bad fs).length≤N.size+1 :=
  (orderedWorkBound ((by decide : 7≤8).trans b) cap h).trans (Nat.le_succ _)
theorem childLoop32 {N : ℕ} {T W : Type*} [Fintype T]
    (child : Unit→ℕ→T→Unit×Outcome N W) (qs : List ℕ)
    (cap : qs.length≤N.size+1) (n : 0<N)
    (tail : ∀q∈qs,∀h,MainInternalDepthFirst.budgetScale N*
      ((univ : Finset T).filter (fun t=>(child h q t).2.failedFlag=true)).card≤Fintype.card T) :
    32*((univ : Finset (Tape T (N.size+1))).filter
      (fun ts=>(run child (N.size+1) qs ts ()).2.failedFlag=true)).card≤Fintype.card (Tape T (N.size+1)) := by
  let E := ((univ : Finset (Tape T (N.size+1))).filter
    (fun ts=>(run child (N.size+1) qs ts ()).2.failedFlag=true)).card
  have a:= (loopFailure child (MainInternalDepthFirst.budgetScale N) (N.size+1) qs () cap tail).trans
    (Nat.mul_le_mul_right _ cap)
  change MainInternalDepthFirst.budgetScale N*E≤(N.size+1)*Fintype.card _ at a
  have pow : 2≤2^N.size := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.size_pos.mpr n)
  have step : (N.size+1)*32≤MainInternalDepthFirst.budgetScale N := by
    unfold MainInternalDepthFirst.budgetScale
    calc
      _ = (16*2)*(N.size+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pow)
  have yes := (Nat.mul_le_mul_right E step).trans a
  rw [Nat.mul_assoc] at yes
  exact Nat.le_of_mul_le_mul_left yes (by omega)

end AuxiliaryExecutedGatePrice
#print axioms AuxiliaryExecutedGatePrice.raw
#print axioms AuxiliaryExecutedGatePrice.misses32
#print axioms AuxiliaryExecutedGatePrice.orderedSmall
#print axioms AuxiliaryExecutedGatePrice.childLoop32
