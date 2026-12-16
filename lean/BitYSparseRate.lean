module

public import BitYSparseTraffic
public import LateInternalOverhead
public import AuxiliaryActualRootLaw

@[expose] public section

/-! On a reached matrix, a polynomial mark allowance costs only a
polynomial in the input length. Uniform volume hypotheses for both rows
and flags give twice their common exponential rate, with arbitrary slack. -/
namespace BitYSparse
open Filter Real IntegerInputScales
open BitSparseResidentLayout
open BitSparseCoreMounted (area)
open NativeMixedLedger (Family)
open NativeObservedArchive (PivotRows)
open NativePhysicalPrepared (Returned)
open FifthOwnRationalPopulation (timeTop)
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

theorem area_bound {m c S j : ℕ} {R : ℝ} (one : 1≤R)
    (hm : (m:ℝ)≤R) (hc : (c:ℝ)≤R) (hs : (S:ℝ)≤2*R) :
    (area m c S j:ℝ) ≤ ((j:ℝ)+11)*R^2 := by
  have hR : 0≤R := zero_le_one.trans one
  have hsquare : 1≤R^2 := one_le_pow₀ one
  have hj := le_mul_of_one_le_right (Nat.cast_nonneg j : (0:ℝ)≤j) hsquare
  have h : (m:ℝ)+1 ≤ 2*R := by linarith only [hm,one]
  unfold area
  push_cast
  calc
    _ ≤ (2*R)*(2*R+R)+(2*R)^2+(j:ℝ)*R^2+R^2 := by gcongr
    _ = _ := by ring

def scale (C : ℕ) := 409654*(512*(C+5))^5*(C+11)

theorem width_price {m c S j b C p : ℕ}
    (hm : m≤2^b) (hc : c≤2^b) (hs : S≤2*2^b) (hj : j≤C*(b+1)^p) :
    409654*(512*(m.size+c.size+S.size+j+1))^5*(j+11) ≤ scale C*(b+1)^(6*(p+1)) := by
  have a := Nat.size_le_size hm
  have d := Nat.size_le_size hc
  have e := Nat.size_le_size hs
  rw [Nat.size_pow] at a d
  rw [mul_comm,←pow_succ,Nat.size_pow] at e
  let x := (b+1)^(p+1)
  have large : b+1≤x := by
    unfold x
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have jx := hj.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (Nat.le_succ p)))
  change j≤C*x at jx
  have width : m.size+c.size+S.size+j+1 ≤ (C+5)*x := by rw [add_mul]; omega
  have mark : j+11 ≤ (C+11)*x := by rw [add_mul]; omega
  calc
    _ ≤ 409654*(512*((C+5)*x))^5*((C+11)*x) := by gcongr
    _ = _ := by
      rw [mul_comm 6 (p+1),pow_mul]
      unfold x scale
      ring

theorem outer_width {r : ℝ} (pos : 0<r) :
    ∀ᶠ N : ℕ in atTop, exp (r*H N) ≤ (2:ℝ)^N.size := by
  filter_upwards [AuxiliaryActualRootLaw.wide (2*r) (by positivity),
    InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N wide sz
  have root : sqrt (N.size:ℝ) ≤ (N.size:ℝ) := sqrt_le_iff.mpr
    ⟨Nat.cast_nonneg _,le_self_pow₀ (Nat.one_le_cast.mpr sz) (by decide : (2:ℕ)≠0)⟩
  have ln2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans log_two_gt_d9.le
  have den := mul_le_mul_of_nonneg_left ln2 (Nat.cast_nonneg N.size : (0:ℝ)≤N.size)
  have arg : r*H N ≤ (N.size:ℝ)*log 2 := by linarith only [wide,root,den]
  rw [←log_pow] at arg
  exact (exp_le_exp.mpr arg).trans_eq (exp_log (by positivity))

theorem quote_rate {a η : ℝ} (ha : 0≤a) (hp : 0<η) (C p : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ m c S j : ℕ, (m:ℝ) ≤ exp ((a+η/4)*H N) →
    (c:ℝ) ≤ exp ((a+η/4)*H N) → (S:ℝ) ≤ 2*exp ((a+η/4)*H N) → j≤C*(N.size+1)^p →
    ((409654*(512*(m.size+c.size+S.size+j+1))^5*area m c S j : ℕ):ℝ) ≤ exp ((2*a+η)*H N) := by
  have plus : 0< a+η/4 := by positivity
  have scale_pos : (0:ℝ)<scale C := by unfold scale; positivity
  filter_upwards [outer_width plus,timeTop.eventually_ge_atTop 0,
    LateInternalOverhead.polynomial (η/2) (scale C) (by positivity) scale_pos (6*(p+1))]
      with N upper H0 poly
  intro m c S j hm hc hs hj
  let R := exp ((a+η/4)*H N)
  have one : 1≤R := Real.one_le_exp (by positivity)
  have price := width_price (by exact_mod_cast hm.trans upper : m≤2^N.size)
    (by exact_mod_cast hc.trans upper : c≤2^N.size)
    (by exact_mod_cast hs.trans (mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ)≤2)) : S≤2*2^N.size) hj
  let W := 409654*(512*(m.size+c.size+S.size+j+1))^5
  have weight : (W:ℝ)*((j:ℝ)+11) ≤ exp (η/2*H N) := by
    apply le_trans _ poly
    exact_mod_cast price
  rw [Nat.cast_mul]
  calc
    _ ≤ (W:ℝ)*(((j:ℝ)+11)*R^2) := mul_le_mul_of_nonneg_left (area_bound one hm hc hs) (Nat.cast_nonneg W)
    _ = (W:ℝ)*((j:ℝ)+11)*R^2 := (mul_assoc _ _ _).symm
    _ ≤ exp (η/2*H N)*R^2 := mul_le_mul_of_nonneg_right weight (sq_nonneg _)
    _ = _ := by unfold R; rw [sq,←exp_add,←exp_add]; congr 1; ring

theorem archive_rate {a η : ℝ} (ha : 0≤a) (hp : 0<η) (C p : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {raw s : ℕ} (F : Family N s) (rows : Returned raw) (pivots : PivotRows s) (j : ℕ),
      ((rows.length+pivots.length:ℕ):ℝ) ≤ exp ((a+η/4)*H N) →
      ((archiveFlags F rows pivots).flatten.length:ℝ) ≤ exp ((a+η/4)*H N) →
      j ≤ C*(N.size+1)^p →
      (archiveBudget F rows pivots j:ℝ) ≤ exp ((2*a+η)*H N) := by
  filter_upwards [quote_rate ha hp C p] with N quote
  intro raw s F rows pivots j hr hi hj
  obtain ⟨hc,hs⟩ := archive_traffic F rows pivots
  apply (Nat.cast_le.mpr (archive_bound F rows pivots j)).trans
  apply quote _ _ _ j hr ((Nat.cast_le.mpr hc).trans hi) _ hj
  apply (Nat.cast_le.mpr hs).trans
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hi (by norm_num)

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.archive_rate
