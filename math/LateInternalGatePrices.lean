module

public import LateInternalCutoffCost

@[expose] public section

/-! Astra 6.2. These are the exact nonpolynomial stage counts of the
native numerical gates. The omitted factors are powers of input bit
length, charged separately. -/
noncomputable section
namespace LateInternalGatePrices

open Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (timeTop)
open FifthIncomingNormalization (y)
open FifthHighBoxes (E)
open NativeLateMainSchedule LateInternalGeometry
open GuardedCantorRecognition (cutoffBits)
open MainInternalRationalOddsScale (high)
open scoped Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 5100000

def genus (y : ℕ) : ℕ := 2^(cutoffBits y+SmallPart.ceilDiv (1001*cutoffBits y) 1000)
def elliptic (y : ℕ) : ℕ :=
  2^(SmallPart.ceilDiv (7071*cutoffBits y) 10000+SmallPart.ceilDiv (500021213*cutoffBits y) 707100000)

theorem genusExact (y L : ℕ) :
    GuardedCantorRecognition.cutoff y*SmallPart.trials (cutoffBits y) L=genus y*L :=
  GuardedCantorRecognition.branchStageBudget y L

theorem ellipticExact (a y L : ℕ) :
    FastEllipticSchedule.width y*FastEllipticSchedule.trials a y L=
        (a.size+y.size+1)^2*L*elliptic y := by
  have reorder (u v P : ℕ) : (2:ℕ)^u*(P*2^v)=P*2^(u+v) := by
    rw [pow_add]
    ac_rfl
  exact reorder (SmallPart.ceilDiv (7071*cutoffBits y) 10000)
    (SmallPart.ceilDiv (500021213*cutoffBits y) 707100000) ((a.size+y.size+1)^2*L)

private theorem ceilDivUpper (a : ℕ) {d : ℕ} (dp : 0<d) :
    (SmallPart.ceilDiv a d:ℝ)≤(a:ℝ)/(d:ℝ)+1 := by
  have den : (0:ℝ)<d := Nat.cast_pos.mpr dp
  have nat : d*SmallPart.ceilDiv a d≤a+d := by
    unfold SmallPart.ceilDiv
    rw [Nat.mul_comm]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have p : (d:ℝ)*(SmallPart.ceilDiv a d:ℝ)≤(a:ℝ)+(d:ℝ) := by exact_mod_cast nat
  calc
    _ ≤ ((a:ℝ)+(d:ℝ))/(d:ℝ) := (le_div_iff₀ den).mpr (by rw [mul_comm];exact p)
    _ = _ := by rw [add_div,div_self den.ne']

private theorem genusLog (y : ℕ) : log (genus y:ℝ)≤(2001/1000:ℝ)*E (cutoffBits y)+log 2 := by
  have q := mul_le_mul_of_nonneg_right (ceilDivUpper (1001*cutoffBits y) (by decide : 0<1000))
    (log_nonneg (by norm_num : (1:ℝ)≤2))
  unfold genus E
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,log_pow] at q ⊢
  linarith only [q]

private theorem ellipticLog (y : ℕ) : log (elliptic y:ℝ)≤(1415/1000:ℝ)*E (cutoffBits y)+2*log 2 := by
  have q := mul_le_mul_of_nonneg_right (ceilDivUpper (7071*cutoffBits y) (by decide : 0<10000))
    (log_nonneg (by norm_num : (1:ℝ)≤2))
  have r := mul_le_mul_of_nonneg_right (ceilDivUpper (500021213*cutoffBits y) (by decide : 0<707100000))
    (log_nonneg (by norm_num : (1:ℝ)≤2))
  have pos : 0≤(cutoffBits y:ℝ)*log 2 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  unfold elliptic E
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,log_pow] at q r ⊢
  nlinarith only [q,r,pos]

theorem actual {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,
    (genus (y N):ℝ)≤exp ((1/10000:ℝ)*H N) ∧
    (genus (2^lower k N):ℝ)≤exp ((1/10000:ℝ)*H N) ∧
    ∀j : ℕ,let e:=levelBits k N (j+1)
      (elliptic (2^cut k N e):ℝ)≤exp ((496/1000:ℝ)*H N) ∧
      (¬high N e→(genus (2^cut k N e):ℝ)≤exp ((1/10000:ℝ)*H N)) := by
  filter_upwards [LateInternalCutoffCost.internal late,
    LateInternalCutoffCost.small late (1/50000) (by norm_num),
    timeTop.eventually_ge_atTop (20000*log 2),timeTop.eventually_gt_atTop 0]
    with N big small rnd hp
  have genusPay (y : ℕ) (h : E (cutoffBits y)≤(1/50000:ℝ)*H N) :
      (genus y:ℝ)≤exp ((1/10000:ℝ)*H N) := by
    apply (log_le_log_iff (by unfold genus;positivity) (exp_pos _)).mp
    rw [log_exp]
    have used := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2001/1000)
    linarith only [genusLog y,used,rnd,hp]
  refine ⟨genusPay _ small.1,genusPay _ small.2.1,?_⟩
  intro j e
  refine ⟨?_,fun low=>genusPay _ (small.2.2 j low)⟩
  apply (log_le_log_iff (by unfold elliptic;positivity) (exp_pos _)).mp
  rw [log_exp]
  have used := mul_le_mul_of_nonneg_left (big j) (by norm_num : (0:ℝ)≤1415/1000)
  linarith only [ellipticLog (2^cut k N e),used,rnd,hp]

end LateInternalGatePrices
set_option linter.hashCommand false in
#print axioms LateInternalGatePrices.actual
