module

public import CompleteScheduleGeometry
public import BitFactoringProgram

@[expose] public section

/-! Astra 6.2. The bit-operation bound costs one fixed polynomial
in bit length beyond the supplied epoch price, including unscheduled
small inputs, multiple outputs, and the fallback scan. -/
noncomputable section
namespace BitScheduleEnvelope
open Filter Real IntegerInputScales FixedProgramDovetail PrintedDovetailPrice
open BitFactoringProgram
open scoped BigOperators Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

private theorem prime_cost (x N : ℕ) : (PhysicalRationalPrimeClock.perCandidate x N:ℝ)=(NativePrimeClockRate.envelope x:ℝ)*((N.size:ℝ)+1)^8 := by
  simp only [PhysicalRationalPrimeClock.perCandidate,NativePrimeClockRate.envelope,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

theorem polynomial (c : ℝ) (pos : 0≤c) (s j : ℕ) (small : ℝ) (nn : 0≤small) :
    ∃ K : ℝ,0<K ∧ ∀N : ℕ,0≤H N → H N≤N.size →
    (2*N.size:ℝ)*((PhysicalRationalPrimeClock.perCandidate NativeLiteralPrimeTest.constant N:ℝ)+
      small+slotPrice s j N.size (exp (c*H N)))≤
      K*((N.size:ℝ)+1)^(s+9)*exp (c*H N) := by
  let a:ℝ:=7+(j:ℝ)+2*c
  let X:=1+∑' i,tail s i
  have tx : 0≤∑' i,tail s i := tsum_nonneg (fun i=>by unfold tail;positivity)
  have xp : 0<X := by dsimp [X];linarith
  let B:ℝ:=8*2^j*a^s*X
  have bp : 0<B := by dsimp [B];positivity
  let V:ℝ:=NativePrimeClockRate.envelope NativeLiteralPrimeTest.constant
  have vp : 0≤V := Nat.cast_nonneg _
  refine ⟨2*(V+small+B),mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (add_nonneg vp nn) bp),?_⟩
  intro N hp size
  let n:ℝ:=N.size
  let C:=exp (c*H N)
  have cn : 1≤C := one_le_exp (mul_nonneg pos hp)
  have cp:=zero_lt_one.trans_le cn
  have np : 0≤n := Nat.cast_nonneg _
  have base : 1≤n+1 := by linarith
  have en:=CompleteScheduleGeometry.exponent_bound pos hp size
  have eb : 1+n+((j:ℝ)+exponent C)≤a*(n+1) := by
    change (exponent C:ℝ)≤(6+2*c)*(1+n) at en
    dsimp only [a]
    nlinarith only [en,mul_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j) np]
  have grow (l : ℕ) (le : l≤s+8) : (n+1)^l≤(n+1)^(s+8) := pow_le_pow_right₀ base le
  have pw : 1≤(n+1)^(s+8) := one_le_pow₀ (n := _) base
  let A:=(n+1)^(s+8)*C
  have unit : 1≤A := (by simpa only [one_mul] using mul_le_mul pw cn zero_le_one (zero_le_one.trans pw))
  have p8 : (n+1)^8≤A := (grow 8 (by omega)).trans (le_mul_of_one_le_right (zero_le_one.trans pw) cn)
  have arg : (0:ℝ)≤1+n+((j:ℝ)+exponent C) := by linarith only [np,(Nat.cast_nonneg j : (0:ℝ)≤j),(Nat.cast_nonneg (exponent C) : (0:ℝ)≤exponent C)]
  have coeff : 0≤(8:ℝ)*C*2^j := mul_nonneg (mul_nonneg (by norm_num) cp.le) (pow_nonneg (by norm_num) _)
  have raw : slotPrice s j N.size C≤B*A := by
    calc
      _ ≤ 8*C*2^j*(a*(n+1))^s*X := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ arg eb s) coeff) xp.le
      _ = B*((n+1)^s*C) := by dsimp only [B];rw [mul_pow];ring
      _ ≤ B*A := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (grow s (by omega)) cp.le) bp.le
  have g : (PhysicalRationalPrimeClock.perCandidate NativeLiteralPrimeTest.constant N:ℝ)=V*(n+1)^8 := prime_cost _ _
  rw [g]
  have middle := add_le_add (add_le_add (mul_le_mul_of_nonneg_left p8 vp) (le_mul_of_one_le_right nn unit)) raw
  have total : V*(n+1)^8+small+slotPrice s j N.size C≤(V+small+B)*A := by
    simpa only [add_mul] using middle
  calc
    _ ≤ (2*n)*((V+small+B)*A) := mul_le_mul_of_nonneg_left total (mul_nonneg (by norm_num) np)
    _ ≤ (2*(n+1))*((V+small+B)*A) := mul_le_mul_of_nonneg_right (by linarith only : 2*n ≤ 2*(n+1)) (mul_nonneg (add_nonneg (add_nonneg vp nn) bp.le) (zero_le_one.trans unit))
    _ = _ := by dsimp only [A,n,C];rw [show s+9=s+8+1 by omega,pow_succ];ring

end BitScheduleEnvelope
set_option linter.hashCommand false in
#print axioms BitScheduleEnvelope.polynomial
