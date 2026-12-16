module

public import BitYSparseRate
public import BitYSparseFlagPoly

@[expose] public section

/-! The reached row count and the maximum individual row volume control
the entire mixed flag construction and the actual mounted invocation. -/
namespace BitYSparse
open Filter Real IntegerInputScales
open BitSparseResidentLayout
open NativeMixedLedger (Family)
open NativeObservedArchive (PivotRows)
open NativePhysicalPrepared (Returned)
open FifthOwnRationalPopulation (timeTop)
open BitFlagScan (scan)
open BitFlagEmitterProfile (outputCount)
open BitFlagScanRate (rate)
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

theorem constant_rate {η C : ℝ} (hp : 0<η) (hc : 0<C) :
    ∀ᶠ N : ℕ in atTop, C ≤ exp (η*H N) := by
  simpa using LateInternalOverhead.polynomial η C hp hc 0

theorem small_row_rate {r δ : ℝ} (hr : 0<r) (hd : 0<δ) (C p : ℕ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ᶠ N : ℕ in atTop, ∀ A m n : ℕ,
      A≤C*(N.size+1)^p → (m:ℝ)≤exp (r*H N) → (n:ℝ)≤exp (ξ*H N) →
      ((rate A m n + outputCount n n:ℕ):ℝ)≤exp (δ*H N) := by
  obtain ⟨K,d,poly⟩ := quadratic_poly
  let ξ := δ/(2*((d:ℝ)+1))
  have xp : 0<ξ := by unfold ξ; positivity
  refine ⟨ξ,xp,?_⟩
  filter_upwards [outer_width hr, timeTop.eventually_ge_atTop 0,
    LateInternalOverhead.polynomial ξ ((C:ℝ)+1) xp (by positivity) p,
    LateInternalOverhead.polynomial ξ 1 xp (by norm_num) 1,
    constant_rate (half_pos hd) (by positivity : 0<((K:ℝ)+1)*4^d)] with N width H0 adr sz extra
  intro A m n ha hm hn
  have size := Nat.size_le_size (show m≤2^N.size by exact_mod_cast hm.trans width)
  rw [Nat.size_pow] at size
  simp only [pow_one,one_mul] at sz
  have A1 : (A:ℝ) ≤ exp (ξ*H N) := by
    apply le_trans _ adr
    have aa := Nat.cast_le (α:=ℝ) |>.mpr ha
    push_cast at aa
    exact aa.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  have size1 : (m.size:ℝ) ≤ exp (ξ*H N) := (show (m.size:ℝ)≤N.size+1 by exact_mod_cast size).trans sz
  have one : 1≤exp (ξ*H N) := Real.one_le_exp (by positivity)
  have arg : (A:ℝ)+n+m.size+1≤4*exp (ξ*H N) := by linarith only [A1,hn,size1,one]
  apply (Nat.cast_le.mpr (poly A m n)).trans
  push_cast
  calc
    _ ≤ ((K:ℝ)+1)*(4*exp (ξ*H N))^d := by gcongr; linarith
    _ = ((K:ℝ)+1)*4^d*exp ((d:ℝ)*(ξ*H N)) := by rw [mul_pow,exp_nat_mul,mul_assoc]
    _ ≤ exp (δ/2*H N)*exp ((d:ℝ)*(ξ*H N)) := mul_le_mul_of_nonneg_right extra (exp_pos _).le
    _ ≤ _ := by
      rw [←exp_add,exp_le_exp]
      have eq : ξ*(2*((d:ℝ)+1))=δ := div_mul_cancel₀ _ (by positivity)
      nlinarith only [congrArg (fun v=>v*H N) eq, mul_nonneg xp.le H0]

theorem build_rate {a η : ℝ} (ha : 0≤a) (hp : 0<η) (C p : ℕ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ᶠ N : ℕ in atTop, ∀ {raw s : ℕ} (F : Family N s)
      (rows : Returned raw) (pivots : PivotRows s) (A j : ℕ),
      ((rows.length+pivots.length:ℕ):ℝ)≤exp ((a+η/16)*H N) →
      ((scan F rows pivots).1:ℝ)≤exp (ξ*H N) →
      A≤C*(N.size+1)^p → j≤C*(N.size+1)^p →
      (((BitFlagMountedCall.build A F rows pivots).2+archiveBudget F rows pivots j:ℕ):ℝ)
        ≤ exp ((2*a+η)*H N) := by
  have rp : 0<a+η/16 := by positivity
  obtain ⟨ξ,xp,small⟩ := small_row_rate rp (by positivity : 0<η/16) C p
  refine ⟨ξ,xp,?_⟩
  filter_upwards [small, timeTop.eventually_ge_atTop 0, archive_rate ha (half_pos hp) C p,
    constant_rate (half_pos hp) (by norm_num : (0:ℝ)<5)] with N rateN H0 arch five
  intro raw s F rows pivots A j hr hx addr mark
  let m := rows.length+pivots.length
  let n := (scan F rows pivots).1
  let R := exp ((a+η/16)*H N)
  let E := exp ((2*a+η/2)*H N)
  have both := rateN A m n addr hr hx
  have rt : (rate A m n:ℝ)≤exp (η/16*H N) := (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans both
  have count : (outputCount n n:ℝ)≤exp (η/16*H N) := (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans both
  have one : 1≤R := Real.one_le_exp (by positivity)
  have hr' : (m:ℝ) ≤ exp ((a+η/2/4)*H N) :=
    hr.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) H0))
  have hi : ((archiveFlags F rows pivots).flatten.length:ℝ) ≤ exp ((a+η/2/4)*H N) := by
    apply (Nat.cast_le.mpr (flags_count F rows pivots n le_rfl)).trans
    rw [Nat.cast_mul]
    apply (mul_le_mul hr count (Nat.cast_nonneg _) (exp_pos _).le).trans_eq
    rw [←exp_add]
    congr 1
    ring
  have solve : (archiveBudget F rows pivots j:ℝ) ≤ E := arch F rows pivots j hr' hi mark
  have built : ((BitFlagMountedCall.build A F rows pivots).2:ℝ) ≤ 4*E := by
    apply (Nat.cast_le.mpr ((BitFlagScan.actual A F rows pivots).trans
      (BitFlagScanRate.quadratic A m n m le_rfl))).trans
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    have doubled : (m:ℝ)+1≤2*R := by
      change (m:ℝ)≤R at hr
      linarith only [hr,one]
    calc
      _ ≤ exp (η/16*H N)*(2*R)^2 := by gcongr
      _ = 4*(exp (η/16*H N)*(R*R)) := by ring
      _ ≤ 4*E := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        unfold R E
        rw [←exp_add,←exp_add,exp_le_exp]
        nlinarith only [mul_nonneg hp.le H0]
  rw [Nat.cast_add]
  calc
    _ ≤ 5*E := by linarith only [built,solve]
    _ ≤ exp (η/2*H N)*E := mul_le_mul_of_nonneg_right five (exp_pos _).le
    _ = _ := by unfold E; rw [←exp_add]; congr 1; ring

theorem actual_rate {a η : ℝ} (ha : 0≤a) (hp : 0<η) (C p : ℕ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ᶠ N : ℕ in atTop, ∀ {raw s : ℕ} (F : Family N s)
      (rows : Returned raw) (pivots : PivotRows s) (j : ℕ) (bits : List Bool),
      ((rows.length+pivots.length:ℕ):ℝ)≤exp ((a+η/16)*H N) →
      ((scan F rows pivots).1:ℝ)≤exp (ξ*H N) → j≤C*(N.size+1)^p →
      let q := BitFlagMountedCall.build 0 F rows pivots
      let M := q.1.2
      let A := addressWidth (reachedFrame M j)
      ((q.2+(A+1)*(BitSparsePaidMounted.solve M j bits).work:ℕ):ℝ) ≤ exp ((2*a+η)*H N) := by
  obtain ⟨ξ,xp,bound⟩ := build_rate ha hp C p
  refine ⟨ξ,xp,?_⟩
  filter_upwards [bound] with N price
  intro raw s F rows pivots j bits hr hx mark q M A
  exact (Nat.cast_le.mpr (Nat.add_le_add_left (BitXUncut.archive_price F rows pivots j bits) _)).trans
    (price F rows pivots 0 j hr hx (Nat.zero_le _) mark)

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.actual_rate
