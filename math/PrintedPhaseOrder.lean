module

public import PhasePatternBudget

@[expose] public section

/-! Astra 6.2. The printed order of inclusion-exclusion and the actual
large score cutoff in the denominator of a full determinant phase.
Y is the logarithm of the cutoff in the paper. -/
noncomputable section
namespace PrintedPhaseOrder
open Real RoundedScoreCutoffs ScaleUnitSieve

def order (Y lam B L : ℝ) := ⌈Y/lam*B^4*L^4⌉₊

theorem schedule (Y lam B L D H ρ : ℝ) (m len : ℕ) (mp : 0<m) (lp : 0<len)
    (large : 16≤L) (lam1 : 1≤lam) (lam2 : lam≤2*L) (B1 : 1≤B) (Bhi : B^4≤L^13)
    (D1 : 1≤D) (Hhi : L^16≤H) (HY : 16*H≤Y*L) (az : 8*B*log D≤L^5/4)
    (ρz : 0≤ρ) (ρhi : 2*ρ+20≤L) (tilt : SmoothEuler.tiltConstant 1≤L/4)
    (mesh : Y*L^24+H*L^8≤log ((len:ℝ)/m)) :
    let z := up (8*B*log D);let U := up (highLog ρ H (8*B*log D) z)
    let k := order Y lam B L;let r := 2*ρ*H+13*B*log D
    2*(UniformPattern.error z k m U len (tau z) 1+(m:ℝ)/len)≤exp (-r)/2 ∧
    (1+(z:ℝ))^(k+1)*((m:ℝ)*U/len)≤exp (-r)/16 ∧
    UniformPattern.error z k m U len (tau z) 1≤1/2 ∧ 4*(H*L)≤(k:ℝ) := by
  intro z U k r
  let Q := log (2*(z:ℝ))
  let C := UniformPattern.cap (tau z) 1
  let a := 8*B*log D
  have L1 : 1≤L := by linarith only [large]
  have L0 := zero_le_one.trans L1
  have Lp := zero_lt_one.trans_le L1
  have ll := zero_lt_one.trans_le lam1
  have cmp {i j : ℕ} (ij : i≤j) := pow_le_pow_right₀ L1 ij
  have p1 (i : ℕ) := one_le_pow₀ (n := i) L1
  have LH : L^6≤H := (cmp (by decide : 6≤16)).trans Hhi
  have H1 := (p1 6).trans LH
  have Hz := zero_le_one.trans H1
  have Yp : 0<Y := pos_of_mul_pos_left (by linarith only [HY,H1] : 0<Y*L) L0
  have aa : 0≤a := mul_nonneg (by linarith only [B1]) (log_nonneg D1)
  obtain ⟨zp,_zlo,zhi⟩ := ceilLog aa
  have z1 : (1:ℝ)≤z := by exact_mod_cast zp
  have zpos := zero_lt_one.trans_le z1
  have lg2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have Qp : 0<Q := log_pos (by linarith only [z1] : 1<2*(z:ℝ))
  have QB : Q≤L^5 := by
    change log (2*(z:ℝ))≤_;rw [log_mul (by norm_num) zpos.ne']
    change log (z:ℝ)≤a+log 2 at zhi
    change a≤_ at az
    linarith only [zhi,az,lg2,le_self_pow₀ L1 (by decide : 5≠0),large]
  have za : log (1+(z:ℝ))≤L^5 := (log_le_log (by positivity) (by linarith only [z1] : 1+(z:ℝ)≤2*z)).trans QB
  have Qform : 1/tau z=Q := by dsimp only [tau,Q];simp
  have Tc : 0≤SmoothEuler.tiltConstant 1 := div_nonneg (exp_pos _).le baselinePos.le
  have C1 : 1≤C := by
    dsimp only [C,UniformPattern.cap];rw [Qform]
    exact one_le_rpow (by linarith only [Qp]) Tc
  have Cp := zero_lt_one.trans_le C1
  have lc : log C≤L^6/4 := by
    dsimp only [C,UniformPattern.cap];rw [Qform,log_rpow (by linarith only [Qp] : 0<1+Q)]
    have g := log_le_sub_one_of_pos (by linarith only [Qp] : 0<1+Q)
    have bnd := mul_le_mul tilt (by linarith only [g,QB] : log (1+Q)≤L^5)
      (log_nonneg (by linarith only [Qp])) (by linarith only [L0] : 0≤L/4)
    exact bnd.trans_eq (by ring)
  have l16 : log (16*C)≤L^6 := by
    rw [log_mul (by norm_num) Cp.ne']
    have v := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
    have v2 := mul_le_mul_of_nonneg_right large (pow_nonneg L0 1)
    have v3 := cmp (by decide : 2≤6)
    nlinarith only [lc,v,v2,v3,large]
  have aH : a≤H := by change a≤_ at az;linarith only [az,cmp (by decide : 5≤6),LH,p1 5]
  have rz : 0≤r := by
    dsimp only [r];exact add_nonneg (mul_nonneg (by linarith only [ρz]) Hz) (mul_nonneg (by linarith only [B1]) (log_nonneg D1))
  have rhi : r≤2*(H*L) := by
    have prod := mul_le_mul_of_nonneg_right ρhi Hz
    change 8*B*log D≤H at aH
    change 2*ρ*H+13*B*log D≤2*(H*L)
    nlinarith only [prod,aH,Hz,mul_nonneg Hz L0]
  have ur := ceilLog (show 0≤highLog ρ H a z from
    mul_nonneg (mul_nonneg (by linarith only [ρz]) (by linarith only [Hz,aa])) Qp.le)
  have uw : log (U:ℝ)≤3*(H*L^6) := by
    have a1 := mul_le_mul ρhi (by linarith only [Hz,aH] : H+a/8≤2*H)
      (by linarith only [aa,Hz] : 0≤H+a/8) L0
    have a2 := mul_le_mul a1 QB Qp.le (mul_nonneg L0 (by linarith only [Hz]))
    have e : L*(2*H)*L^5=2*(H*L^6) := by ring
    have uu : log (U:ℝ)≤(2*ρ+20)*(H+a/8)*Q+log 2 := ur.2.2
    nlinarith only [uu,a2,e,lg2,mul_le_mul_of_nonneg_left (p1 6) Hz,H1]
  have k0 : Y/lam*B^4*L^4≤(k:ℝ) := Nat.le_ceil _
  have kr : (k:ℝ)≤Y*L^17+1 := by
    have positive : 0≤Y/lam*B^4*L^4 := mul_nonneg (mul_nonneg (div_nonneg Yp.le ll.le) (pow_nonneg (zero_le_one.trans B1) 4)) (pow_nonneg L0 4)
    have p := Nat.ceil_lt_add_one positive
    have frac := div_le_self Yp.le lam1
    have bnd := mul_le_mul_of_nonneg_right (mul_le_mul frac Bhi (pow_nonneg (zero_le_one.trans B1) _) Yp.le) (pow_nonneg L0 4)
    change (k:ℝ)<_ at p
    linarith only [p,bnd,show Y*L^13*L^4=Y*L^17 by ring]
  have kl : 4*(H*L)≤(k:ℝ) := by
    have b := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 4) B1) (div_nonneg Yp.le ll.le)
    rw [mul_one] at b
    have s := (mul_le_mul_of_nonneg_right b (pow_nonneg L0 4)).trans k0
    have y : Y*L^4≤(k:ℝ)*lam := by
      apply (div_le_iff₀ ll).mp;convert s using 1;ring
    have k2 := mul_le_mul_of_nonneg_left lam2 (Nat.cast_nonneg k)
    have hl := mul_le_mul_of_nonneg_right HY (pow_nonneg L0 3)
    have t := mul_le_mul_of_nonneg_left (cmp (by decide : 2≤3)) Hz
    have q : 4*(H*L)* (2*L)≤(k:ℝ)*(2*L) := by nlinarith only [y,k2,hl,t,mul_nonneg Hz (pow_nonneg L0 3)]
    exact le_of_mul_le_mul_right q (by linarith only [Lp])
  have hl1 := (mul_one H).symm.le.trans (mul_le_mul_of_nonneg_left L1 Hz)
  have kp := Nat.cast_pos.mp (by linarith only [kl,hl1,H1] : 0<(k:ℝ))
  have ord : exp 1*log C≤(k:ℝ)*exp (-1) := by
    rw [exp_neg,←div_eq_mul_inv];apply (le_div_iff₀ (exp_pos 1)).mpr
    have e3 : exp 1≤3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    have v1 := mul_le_mul e3 lc (log_nonneg C1) (by norm_num : (0:ℝ)≤3)
    have v2 := mul_le_mul v1 e3 (exp_pos 1).le (by positivity)
    nlinarith only [v2,kl,hl1,LH,H1]
  have pay : r+log (16*C)≤(k:ℝ) := by linarith only [rhi,l16,kl,hl1,LH]
  have width : r+log (16*C)+((k:ℝ)+1)*log (1+(z:ℝ))+log (U:ℝ)≤log ((len:ℝ)/m) := by
    apply le_trans _ mesh
    have b := mul_le_mul (add_le_add_left kr 1) za (log_nonneg (by linarith only [z1])) (by positivity)
    have yy := mul_le_mul_of_nonneg_left (cmp (by decide : 22≤24)) Yp.le
    have h7 := mul_le_mul_of_nonneg_right large (pow_nonneg L0 6)
    have l7 : 8*L^6≤L^8 := by nlinarith only [h7,cmp (by decide : 7≤8),pow_nonneg L0 6]
    have hor := mul_le_mul_of_nonneg_left l7 Hz
    have LHh := mul_le_mul_of_nonneg_left (le_self_pow₀ L1 (by decide : 6≠0)) Hz
    have HH := (mul_one H).symm.le.trans (mul_le_mul_of_nonneg_left (p1 6) Hz)
    nlinarith only [b,yy,hor,LHh,HH,rhi,l16,uw,cmp (by decide : 5≤6),LH]
  obtain ⟨edge,den,full⟩ := PhasePatternBudget.prices z k m U len (tau z) 1 r kp mp ur.1 lp C1 ord pay width
  have sm := (exp_le_one_iff.mpr (neg_nonpos.mpr rz))
  have tight := div_le_div_of_nonneg_left (exp_pos (-r)).le (by norm_num : (0:ℝ)<16)
    (by linarith only [C1] : 16≤16*C)
  exact ⟨full,edge.trans tight,by linarith only [den,sm],kl⟩

end PrintedPhaseOrder
#print axioms PrintedPhaseOrder.schedule
