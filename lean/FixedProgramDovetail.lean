module

public import FairRestartDeadline
public import PrintedDovetailPrice

@[expose] public section

/-! Astra 6.2. Integer threshold for the priced, restarted program.
The factor slot consumes its own random prefix and charges each reset. -/
namespace FixedProgramDovetail
open FairStoppedSuffix FairStoppedSuffix.Reader PrintedDovetailRound PrintedDovetailExecution PrintedDovetailPrice FairRestartDeadline

def slot {N : ℕ} (programs : ℕ → Epoch (Factor N)) : Slots N :=
  fun m j => Epoch.resume (programs j) (allowance m j) (programs j)

noncomputable def exponent (priceCap : ℝ) : ℕ := Nat.clog 2 ⌈4*priceCap⌉₊

theorem threshold (priceCap : ℝ) (base : 1≤priceCap) :
    4*priceCap≤(2:ℝ)^exponent priceCap ∧ (2:ℝ)^exponent priceCap<8*priceCap := by
  have c : 1<⌈4*priceCap⌉₊ := Nat.lt_ceil.mpr (by push_cast;linarith)
  have positive : 0<exponent priceCap := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using c)
  constructor
  · have upper : ⌈4*priceCap⌉₊≤2^exponent priceCap := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp le_rfl
    have cap := Nat.ceil_le.mp upper
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using cap
  · obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : exponent priceCap≠0)
    have lower : 2^k<⌈4*priceCap⌉₊ := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mp (by change k<exponent priceCap;omega)
    have small:=Nat.lt_ceil.mp lower
    simp only [Nat.cast_pow,Nat.cast_ofNat] at small
    rw [h,pow_succ]
    linarith

theorem on_time {N : ℕ} (programs : ℕ→Epoch (Factor N)) (j : ℕ)
    (priceCap : ℝ) (base : 1≤priceCap) (works : (programs j).fail<1) (priced : Epoch.price (programs j)≤priceCap)
    (m : ℕ) (admitted : j+exponent priceCap≤m) :
    (slot programs m j).mean miss≤1/4 := by
  apply Epoch.quarter _ works (by unfold allowance;positivity)
  have upper : (2:ℝ)^exponent priceCap≤2^(m-j) := pow_le_pow_right₀ (by norm_num) (by omega)
  have small:=(threshold priceCap base).1
  simp only [allowance,Nat.cast_pow,Nat.cast_ofNat]
  linarith

theorem expected {N : ℕ} (programs : ℕ→Epoch (Factor N)) (n s j k : ℕ) (pos : 0<j)
    (priceCap : ℝ) (base : 1≤priceCap) (works : (programs j).fail<1) (priced : Epoch.price (programs j)≤priceCap) :
    (run (slot programs) (budget n s) ((j+exponent priceCap-1)+k) 1 (.searching 2)).mean cost ≤
       8*priceCap*2^j*(1+n+(j+exponent priceCap):ℝ)^s*(1+∑' i,tail s i) := by
  let a:=j+exponent priceCap-1
  have eq : 1+a=j+exponent priceCap := by dsimp only [a];omega
  have bound := full (slot programs) n s k a j pos (by omega)
     (fun m hm => on_time programs j priceCap base works priced m (by omega))
  rw [eq] at bound
  apply bound.trans
  have mult : 0≤1+∑' i,tail s i := add_nonneg zero_le_one (tsum_nonneg (fun i=>by unfold tail;positivity))
  apply mul_le_mul_of_nonneg_right _ mult
  simp only [budget,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have e:=(threshold priceCap base).2.le
  nlinarith only [mul_le_mul_of_nonneg_left e (show 0≤(2:ℝ)^j by positivity)]

end FixedProgramDovetail
set_option linter.hashCommand false in
#print axioms FixedProgramDovetail.expected
