module

public import ScheduledSignedWindow

@[expose] public section

/-! Astra 6.2. Uniform score and cutoff ranges for every box whose
saddle index lies between two fixed multiples of the field degree
scale. The constants are simultaneous over all such indices. -/
noncomputable section
namespace ComparableBoxIndices
open Real Filter IntegerInputScales RoundedScoreCutoffs
open scoped Topology

structure Ranges (N : ℕ) (u A ρ J : ℝ) : Prop where
  u8 : 8≤u
  upper : u≤D N
  logUpper : TiltedPrimeBand.L u≤L N
  logLower : L N≤5*TiltedPrimeBand.L u
  small : u^10≤(IntegerPhaseDenominator.z N:ℝ)
  large : log (2*(IntegerPhaseDenominator.z N:ℝ))≤(TiltedPrimeBand.L u)^5
  score : 1+A*J*(TiltedPrimeBand.L u)^5≤(L N)^6
  smallRange : (L N)^16≤J*(TiltedPrimeBand.L u)^16
  largeRange : highLog ρ (H N) (IntegerPhaseDenominator.a N) (IntegerPhaseDenominator.z N)+log 2≤J*u*(TiltedPrimeBand.L u)^5

theorem uniform (C A ρ : ℝ) (c1 : 1≤C) (az : 0≤A) (rz : 0≤ρ) :
    ∃J : ℝ, 0≤J ∧ ∀ᶠ N : ℕ in atTop,∀u : ℝ,
    (D N)^(1/3:ℝ)≤C*u → u≤C*(D N)^(1/3:ℝ) → Ranges N u A ρ J := by
  let K := 4*C*(2*ρ+20)*4100
  let J := 5^16+(K+1)*5^5
  have cz := zero_le_one.trans c1
  have cp := zero_lt_one.trans_le c1
  have cz' : 0≤2*ρ+20 := by linarith only [rz]
  have kz : 0≤K := by dsimp only [K];positivity
  have jz : 0≤J := by dsimp only [J];positivity
  refine ⟨J,jz,?_⟩
  filter_upwards [IntegerInputScales.schedule ρ,bits,
    Ltop.eventually_ge_atTop (100*(log C+10)),Ltop.eventually_ge_atTop (4100*5^5),
    Ltop.eventually_ge_atTop (1+A*J)] with N sc bs geom zlarge AJ
  intro u lo hi
  let d := D N;let l := L N;let r := d^(1/3:ℝ)
  let v := TiltedPrimeBand.L u;let h := H N;let z := IntegerPhaseDenominator.z N
  have d1 : 1≤d := by linarith only [sc.1]
  have dpos := zero_lt_one.trans_le d1
  have l1 : 1≤l := by linarith only [sc.2.1]
  have lz := zero_le_one.trans l1
  have rp : 0<r := rpow_pos_of_pos dpos _
  have pos : 0<u := pos_of_mul_pos_right (rp.trans_le lo) cz
  have lc := log_nonneg c1
  have ld := log_nonneg d1
  have l2z := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l2h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have l8 : log (8:ℝ)=3*log 2 := by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num
  have lr : log r=log d/3 := by rw [show r=d^(1/3:ℝ) by rfl,log_rpow dpos];ring
  have leq : l=log 2+log d := log_mul (by norm_num) dpos.ne'
  have veq : v=log 8+log u := log_mul (by norm_num) pos.ne'
  have g₁ := log_le_log rp lo
  have g₂ := log_le_log pos hi
  change log r≤log (C*u) at g₁
  change log u≤log (C*r) at g₂
  rw [log_mul cp.ne' pos.ne',lr] at g₁
  rw [log_mul cp.ne' rp.ne',lr] at g₂
  change 100*(log C+10)≤l at geom
  have u8 := (log_le_log_iff (by norm_num : (0:ℝ)<8) pos).mp (by linarith only [g₁,geom,leq,l2h,l8,lc])
  have uz := zero_le_one.trans (show 1≤u by linarith only [u8])
  have v1 : 1≤v := by linarith only [g₁,geom,leq,l2h,l8,lc,veq,l2z]
  have vz := zero_le_one.trans v1
  have vu : v≤l := by linarith only [g₂,geom,leq,veq,l8,l2h,l2z,lc]
  have lv : l≤5*v := by linarith only [g₁,geom,leq,veq,l8,l2h,l2z,lc]
  have ud := (log_le_log_iff pos dpos).mp (by linarith only [g₂,geom,leq,l2h,lc])
  have half : 10*log u≤8*log d := by linarith only [g₂,geom,leq,l2h,lc]
  let a := IntegerPhaseDenominator.a N
  have Bb := sc.2.2.2.2.1
  have aa : 0≤a := mul_nonneg (by linarith only [Bb]) ld
  obtain ⟨zp,zlo,zhi⟩ := ceilLog aa
  have zr : 0<(z:ℝ) := Nat.cast_pos.mpr zp
  have bd := mul_le_mul_of_nonneg_right Bb ld
  have zs := (log_le_log_iff (pow_pos pos 10) zr).mp (by
    rw [log_pow];change 8*B N*log d≤log (z:ℝ) at zlo;norm_num only [Nat.cast_ofNat];nlinarith only [bd,zlo,half])
  have lg := log_le_log dpos (by linarith only [d1] : d≤2*d)
  have ab := mul_le_mul bs lg ld (by positivity)
  have zl : log (2*(z:ℝ))≤4100*l^4 := by
    rw [log_mul (by norm_num) zr.ne']
    change log (z:ℝ)≤8*B N*log d+log 2 at zhi
    change B N*log d≤512*l^3*l at ab
    nlinarith only [ab,zhi,l2h,one_le_pow₀ (n := 4) l1]
  have v4 := pow_le_pow_left₀ lz lv 4
  have v5 := pow_le_pow_left₀ lz lv 5
  have v16 := pow_le_pow_left₀ lz lv 16
  have zbig : 4100*5^4≤v := by change 4100*5^5≤l at zlarge;linarith only [zlarge,lv]
  have zcap := mul_le_mul_of_nonneg_right zbig (pow_nonneg vz 4)
  have zL : log (2*(z:ℝ))≤v^5 := by nlinarith only [zl,v4,zcap]
  have score := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vz vu 5) (mul_nonneg az jz)
  have sc6 := mul_le_mul_of_nonneg_right AJ (pow_nonneg lz 5)
  have smallJ : (5:ℝ)^16≤J := by dsimp only [J];nlinarith only [kz]
  have smallR := (v16.trans_eq (by ring : (5*v)^16=5^16*v^16)).trans (mul_le_mul_of_nonneg_right smallJ (pow_nonneg vz 16))
  have ram := sc.2.2.2.1
  have hb : h≤2*C*u*l := by
    change r*lam N≤_
    have ab := mul_le_mul lo ram (zero_le_one.trans sc.2.2.1) (mul_nonneg cz uz)
    nlinarith only [ab]
  have largeH := sc.2.2.2.2.2.2.1
  have au := sc.2.2.2.2.2.2.2.1
  have ah : a/8≤h := by
    change l^16≤h at largeH
    change a≤l^5/4 at au
    nlinarith only [au,largeH,pow_le_pow_right₀ l1 (by decide : 5≤16),pow_nonneg lz 5]
  have aH : h+a/8≤4*C*u*l := by linarith only [ah,hb]
  have z1 : (1:ℝ)≤z := by exact_mod_cast zp
  have zlow : 0≤log (2*(z:ℝ)) := log_nonneg (by linarith only [z1])
  have hm := mul_le_mul aH zl zlow (by positivity)
  have hp := mul_le_mul_of_nonneg_left hm cz'
  have keq : (2*ρ+20)*(4*C*u*l*(4100*l^4))=K*u*l^5 := by dsimp only [K];ring
  rw [keq] at hp
  have hh : highLog ρ h a z≤K*u*l^5 := by simpa only [highLog,mul_assoc] using hp
  have fifth := (mul_le_mul_of_nonneg_left v5 (mul_nonneg kz uz))
  have plus : log 2≤u*v^5 := l2h.trans (by nlinarith only [u8,one_le_pow₀ (n := 5) v1,mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 5) v1) uz])
  have Jbound : K*5^5+1≤J := by dsimp only [J];norm_num;linarith
  have mulJ := mul_le_mul_of_nonneg_right Jbound (mul_nonneg uz (pow_nonneg vz 5))
  refine ⟨u8,ud,vu,lv,zs,zL,?_,smallR,?_⟩
  · change _≤l^6
    change (1+A*J)*l^5≤l*l^5 at sc6
    nlinarith only [score,sc6,one_le_pow₀ (n := 5) l1]
  · nlinarith only [hh,fifth,plus,mulJ]

end ComparableBoxIndices
#print axioms ComparableBoxIndices.uniform
