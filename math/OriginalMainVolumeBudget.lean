module

public import OriginalUniformGaussianEnvelope
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The complete original-volume estimate pays both actual
scalar references and the amplified local envelopes at a fixed power
of D. The modulus range is large enough for the finite tape charge. -/
noncomputable section
namespace OriginalMainVolumeBudget

open Filter Real IntegerInputScales OriginalUniformSignedScales
open PhysicalPointTest
open scoped Topology Classical

set_option maxRecDepth 7000

theorem normalize (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(e e' U U' h h' : ℕ) (o : Request e) (o' : Request e') (x : ℝ),
    h≤N → h'≤N → exp (-H N)≤ref o U h → exp (-H N)≤ref o' U' h' →
    let W := SignedPhysicalPlane.bound o N U h C (power 2048) (32*257*L N)
    let W' := SignedPhysicalPlane.bound o' N U' h' C (power 2048) (32*257*L N)
    |x|≤74*(W*W')*(D N)^(-8*B N)+3*exp (-(100*H N)) →
    |x|≤(ref o U h)*(ref o' U' h')*(D N)^(-8*B N+800001) := by
  let K := max (exp 4) (max 75 (2000*(1+C)))
  filter_upwards [geometry,IntegerInputScales.schedule 0,bits,Dtop.eventually_ge_atTop K,
    Ltop.eventually_ge_atTop 16,eventually_gt_atTop (0:ℕ)] with N geo sc Bcap big L16 np
  intro e e' U U' h h' o o' x hN h'N dL dL' W W' crit
  let d := ref o U h
  let d' := ref o' U' h'
  let q := (D N)^(-8*B N)
  have dp := zero_lt_one.trans_le geo.1
  have d2 : (2:ℝ)≤D N := (by norm_num : (2:ℝ)≤75).trans
    ((le_max_left 75 (2000*(1+C))).trans ((le_max_right _ _).trans big))
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have pref := (le_max_right 75 (2000*(1+C))).trans ((le_max_right _ _).trans big)
  have exp4 := (le_max_left (exp 4) _).trans big
  have D75 := (le_max_left 75 (2000*(1+C))).trans ((le_max_right _ _).trans big)
  have logD := log_nonneg geo.1
  have LL : L N≤2*log (D N) := by
    change log (2*D N)≤_
    rw [log_mul (by norm_num) dp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) d2]
  have DL : log (D N)≤L N := log_le_log dp (by change D N≤2*D N;linarith only [dp])
  have size : (N.size:ℝ)≤(D N)^3 := by
    have e : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
    have s := IntegerInputScales.logSize np
    have t := mul_le_mul_of_nonneg_left geo.2.2.2.2 dp.le
    have d3 : 3≤D N := (by norm_num : (3:ℝ)≤75).trans D75
    nlinarith only [e,s,t,mul_le_mul_of_nonneg_right d3 (sq_nonneg (D N)),geo.1,sq_nonneg (D N-1)]
  have coarse : exp (4+32*257*L N)≤(D N)^(16449:ℝ) := by
    rw [rpow_def_of_pos dp]
    apply exp_le_exp.mpr
    have a := log_le_log (exp_pos 4) exp4
    rw [log_exp] at a
    linarith only [LL,a]
  have scale (b : ℕ) (bN : b≤N) : (b.size:ℝ)≤(D N)^(3:ℝ) := by
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
    exact (Nat.cast_le.mpr (Nat.size_le_size bN)).trans size
  have side {e : ℕ} (o : Request e) (U h : ℕ) (hN : h≤N) (dz : 0≤ref o U h) :
      SignedPhysicalPlane.bound o N U h C (power 2048) (32*257*L N)≤ref o U h*(D N)^(400000:ℝ) := by
    let n := ref o U h
    let D₀ := D N
    have b₁ := mul_le_mul_of_nonneg_right pref (rpow_nonneg dp.le (24+power 2048))
    have b₂ := mul_le_mul (scale h hN) coarse (exp_pos _).le (rpow_nonneg dp.le 3)
    have b₃ := mul_le_mul b₁ b₂ (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
      (mul_nonneg dp.le (rpow_nonneg dp.le _))
    have good := mul_le_mul_of_nonneg_right b₃ dz
    have eq : D₀*D₀^(24+power 2048)*((D₀^(3:ℝ))*D₀^(16449:ℝ))*n=
        n*D₀^(1+(24+power 2048)+(3+16449)) := by
      calc
        _ = n*((D₀^(1:ℝ)*D₀^(24+power 2048))*(D₀^(3:ℝ)*D₀^(16449:ℝ))) := by
          rw [rpow_one];ring
        _ = _ := by dsimp only [D₀];rw [←rpow_add dp,←rpow_add dp,←rpow_add dp]
    calc
      _ ≤ D₀*D₀^(24+power 2048)*((D₀^(3:ℝ))*D₀^(16449:ℝ))*n := by
        convert good using 1
        dsimp only [SignedPhysicalPlane.bound,SignedCellNormalization.envelope,n]
        ring
      _ = _ := eq
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le geo.1 (by norm_num [power])) dz
  have z : 0≤d := (exp_pos _).le.trans dL
  have z' : 0≤d' := (exp_pos _).le.trans dL'
  have nonneg {e : ℕ} (o : Request e) (U h : ℕ) (dz : 0≤ref o U h) :
      0≤SignedPhysicalPlane.bound o N U h C (power 2048) (32*257*L N) := by
    unfold SignedPhysicalPlane.bound SignedCellNormalization.envelope
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [C0])) (rpow_nonneg dp.le _))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (exp_pos _).le dz))
  have pay := mul_le_mul (side o U h hN z) (side o' U' h' h'N z') (nonneg o' U' h' z')
    (mul_nonneg z (rpow_nonneg dp.le _))
  have pay' : W*W'≤d*d'*(D N)^(800000:ℝ) := by
    have eq : d*(D N)^(400000:ℝ)*(d'*(D N)^(400000:ℝ))=d*d'*(D N)^(800000:ℝ) := by
      rw [show d*(D N)^(400000:ℝ)*(d'*(D N)^(400000:ℝ))=d*d'*((D N)^(400000:ℝ)*(D N)^(400000:ℝ)) by ring,
        ←rpow_add dp];norm_num
    exact pay.trans_eq eq
  have L0 : 0≤L N := (by norm_num : (0:ℝ)≤16).trans L16
  have bigL : (4096:ℝ)≤(L N)^3 := by
    simpa only [show (16:ℝ)^3=4096 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤16) L16 3
  have payB : 8*B N*log (D N)≤H N := by
    have a := mul_le_mul Bcap DL logD (mul_nonneg (by norm_num) (pow_nonneg L0 3))
    have b := mul_le_mul_of_nonneg_right bigL (pow_nonneg L0 4)
    have c : (L N)^7≤(L N)^16 := pow_le_pow_right₀ (by linarith only [L16] : 1≤L N) (by decide)
    have Hcap := sc.2.2.2.2.2.2.1
    nlinarith only [a,b,c,Hcap]
  have qfloor : exp (-H N)≤q := by
    dsimp only [q]
    rw [rpow_def_of_pos dp]
    exact exp_le_exp.mpr (by linarith only [payB])
  have tail : 3*exp (-(100*H N))≤d*d'*q := by
    have a := mul_le_mul dL dL' (exp_pos _).le z
    have b := mul_le_mul a qfloor (exp_pos _).le (mul_nonneg z z')
    apply le_trans _ b
    rw [←exp_add,←exp_add,←exp_log (by norm_num : (0:ℝ)<3),←exp_add]
    exact exp_le_exp.mpr (by linarith only [H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)])
  have q0 : 0≤q := rpow_nonneg dp.le _
  have d0 : 0≤d*d' := mul_nonneg z z'
  have pow1 : 1≤(D N)^(800000:ℝ) := one_le_rpow geo.1 (by norm_num)
  have budget := mul_le_mul_of_nonneg_right pay' q0
  have extra := mul_le_mul_of_nonneg_left pow1 (mul_nonneg d0 q0)
  have many := mul_le_mul_of_nonneg_right D75 (mul_nonneg (mul_nonneg d0 q0) (rpow_nonneg dp.le (800000:ℝ)))
  have eq : D N*(d*d'*q*(D N)^(800000:ℝ))=d*d'*(D N)^(-8*B N+800001) := by
    dsimp only [q]
    rw [show D N*(d*d'*(D N)^(-8*B N)*(D N)^(800000:ℝ))=
      d*d'*(((D N)^(-8*B N)*(D N)^(800000:ℝ))*(D N)^(1:ℝ)) by rw [rpow_one];ring,
      ←rpow_add dp,←rpow_add dp]
    congr 1
    ring
  rw [eq] at many
  change |x|≤74*(W*W')*q+3*exp (-(100*H N)) at crit
  nlinarith only [crit,tail,budget,extra,many]

theorem published : ∀ᶠ N : ℕ in atTop,
    (D N)^(-8*B N+800001)+(D N)^(-8*B N)≤(D N)^(-7*B N) := by
  have size₂ := InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop
  filter_upwards [size₂.eventually_ge_atTop 100,Dtop.eventually_ge_atTop 2] with N j d2
  have D1 := (by norm_num : (1:ℝ)≤2).trans d2
  have Dp := zero_lt_one.trans_le D1
  have j₀ : (100:ℝ)≤N.size.size := Nat.cast_le.mpr j
  have b : 800002≤B N := by
    change 800002≤(10+(N.size.size:ℝ))^3
    exact (by norm_num : (800002:ℝ)≤110^3).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [j₀]) 3)
  have p1 := rpow_le_rpow_of_exponent_le D1 (show -8*B N≤ -8*B N+800001 by linarith)
  have p2 := mul_le_mul_of_nonneg_right d2 (rpow_nonneg Dp.le (-8*B N+800001))
  have eq : D N*(D N)^(-8*B N+800001)=(D N)^(1+(-8*B N+800001)) := by
    rw [rpow_add Dp 1 (-8*B N+800001),rpow_one]
  apply le_trans _ (rpow_le_rpow_of_exponent_le D1 (show 1+(-8*B N+800001)≤ -7*B N by linarith only [b]))
  rw [←eq]
  linarith only [p1,p2]

end OriginalMainVolumeBudget

#print axioms OriginalMainVolumeBudget.normalize
#print axioms OriginalMainVolumeBudget.published
