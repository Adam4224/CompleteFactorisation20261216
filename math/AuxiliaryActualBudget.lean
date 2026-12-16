module

public import AuxiliaryTaggedBudget

@[expose] public section

/-! Astra 6.2. All twenty auxiliary boxes admit an exponentially small
relative squared rational residual under their original phase measure. -/
noncomputable section
namespace AuxiliaryActualBudget
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryTaggedEnergy AuxiliaryFieldGeometry
open scoped Topology Classical
set_option maxHeartbeats 1000000

theorem space (δv E : ℝ) (vp : 0<δv) (ep : 0<E) :
    ∀ᶠ N : ℕ in atTop,(alphabet δv E N)^2≤height d N ∧ alphabet δv E N≤3*height d N/4 := by
  filter_upwards [alphabetPower d δv E (1/2) constants.1 vp ep (by norm_num),
    (AuxiliaryRationalReference.alphTop δv E vp ep).eventually_ge_atTop 2] with N bound two
  rw [←sqrt_eq_rpow] at bound
  have h := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp bound
  have h' : (alphabet δv E N)^2≤height d N := by exact_mod_cast h
  have z : 2*(alphabet δv E N)≤(alphabet δv E N)^2 := by
    simpa only [sq] using Nat.mul_le_mul_right (alphabet δv E N) two
  exact ⟨h',by omega⟩

theorem room {M V p : ℕ} (vol : V^2≤M) : tops M V p*V≤M^2 := by
  calc
    _ ≤ M*V*V := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    _ = M*(V^2) := by ring
    _ ≤ _ := by simpa only [sq] using Nat.mul_le_mul_left M vol

theorem overhead {r : Row} (hr : r∈table) (ε : ℝ) (small : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀p : ℕ,
      4224*log (height d N:ℝ)*(tops (height d N) (alphabet d (value r.width) N) p*alphabet d (value r.width) N).size
      ≤exp (ε*H N) := by
  let c := 1/d+1
  have cp : 0<c := by dsimp only [c];have hd := constants.1;positivity
  let K := 4224*c*(4*c+1)
  have Kp : 0<K := by dsimp only [K];positivity
  have L : Tendsto (fun N=>log (H N)/H N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp timeTop
  have C : Tendsto (fun N=>log K/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log K)
  have F := C.add (L.const_mul 4)
  simp only [mul_zero,add_zero] at F
  filter_upwards [space d (value r.width) constants.1 (realRow hr).1,logHeightBound d constants.1,
    lamTop.eventually_ge_atTop 1,scaleTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 1,
    (heightTop d constants.1).eventually_ge_atTop 1,F.eventually (gt_mem_nhds small)] with N sp h lam x Hp mp lim
  intro p
  let M := height d N
  let V := alphabet d (value r.width) N
  let T := tops M V p*V
  have w : workScale N≤(H N)^2 := by
    change rootScale N*H N≤(H N)^2
    have le : rootScale N≤H N := le_mul_of_one_le_right (zero_le_one.trans x) lam
    simpa only [sq] using mul_le_mul_of_nonneg_right le (zero_le_one.trans Hp)
  have mcap : log (M:ℝ)≤c*(H N)^2 := h.2.2.trans (mul_le_mul_of_nonneg_left w cp.le)
  have sz := (Nat.cast_le.mpr (Nat.size_le_size (room (p:=p) sp.1)) : (T.size:ℝ)≤(M^2).size).trans
    (logSize (Nat.pow_pos mp : 0<M^2))
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at sz
  have ts : (T.size:ℝ)≤(4*c+1)*(H N)^2 := by nlinarith only [sz,mcap,one_le_pow₀ (n := 2) Hp]
  have z := mul_le_mul mcap ts (Nat.cast_nonneg _) (mul_nonneg cp.le (sq_nonneg _))
  have g : 4224*log (M:ℝ)*(T.size:ℝ)≤K*(H N)^4 := by
    apply le_trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ)≤4224))
    exact le_of_eq (by dsimp only [K];ring)
  apply g.trans
  apply (log_le_log_iff (mul_pos Kp (pow_pos (zero_lt_one.trans_le Hp) 4)) (exp_pos _)).mp
  rw [log_mul Kp.ne' (pow_ne_zero _ (zero_lt_one.trans_le Hp).ne'),log_pow,log_exp]
  change log K/H N+4*(log (H N)/H N)<ε at lim
  have eq : (log K+4*log (H N))/H N=log K/H N+4*(log (H N)/H N) := by ring
  rw [←eq] at lim
  exact ((div_lt_iff₀ (zero_lt_one.trans_le Hp)).mp lim).le

theorem trueReference (rh : RiemannHypothesis) {r : Row} (hr : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
    requests r N q p → exp ((72/100:ℝ)*H N)≤ref r N q p := by
  filter_upwards [rational rh hr (1/1000) (by norm_num),timeTop.eventually_gt_atTop 0] with N g hp
  intro q p pp cond req
  apply le_trans _ (g q p pp cond req)
  apply exp_le_exp.mpr (mul_le_mul_of_nonneg_right _ hp.le)
  have h := (realRow hr).2.2.2.2.2.1
  linarith only [h]

theorem actual (rh : RiemannHypothesis) {r : Row} (hr : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
    requests r N q p →
    let M := height d N
    let V := alphabet d (value r.width) N
    let y := alphabet mainD a N
    price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q) ≤exp (-(71/100:ℝ)*H N)*(ref r N q p)^2 := by
  have m := heightTop d constants.1
  filter_upwards [trueReference rh hr,overhead hr (1/100) (by norm_num),m.eventually_ge_atTop 32,
    m.eventually priceSmall,space d (value r.width) constants.1 (realRow hr).1] with N lower poly m32 pm vol
  intro q p pp cond req M V y
  have qp : 0<q := cond.elim (fun eq=>eq ▸ (by decide)) (fun h=>h.1.pos)
  have ref0 := (exp_pos _).le.trans (lower q p pp cond req)
  have z := AuxiliaryTaggedBudget.finite (p:=p) (y:=y) rh qp m32 pm vol.1
  have pay := mul_le_mul_of_nonneg_right (lower q p pp cond req) (exp_pos (-(71/100:ℝ)*H N)).le
  rw [←exp_add,←add_mul,show (72/100:ℝ)+ -(71/100)=1/100 by norm_num] at pay
  exact z.trans ((mul_le_mul_of_nonneg_right ((poly p).trans pay) ref0).trans_eq (by ring))

end AuxiliaryActualBudget
#print axioms AuxiliaryActualBudget.actual
