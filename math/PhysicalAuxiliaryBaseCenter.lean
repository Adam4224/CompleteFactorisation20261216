module

public import PhysicalAuxiliaryLatticeTail
public import Mathlib.Data.Nat.Size
public import FifthBaseCenter

@[expose] public section

/-! Astra 6.2. The sampled rational anchor bounds every corrected coefficient centre at any auxiliary degree scale below two. -/
noncomputable section
namespace PhysicalAuxiliaryBaseCenter
open Filter Real IntegerInputScales ActualFieldDegree FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint FifthChildAlgebra FifthBaseCenter
open scoped Topology Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
theorem scales (δ : ℝ) (dp : 0<δ) (du : δ<2) :
    ∀ᶠ N : ℕ in atTop,2^degree δ N≤height δ N ∧
      8*((degree δ N:ℝ)+1)*((degree δ N:ℝ)+3)≤(noise N:ℝ) := by
  have gap := (degFraction δ dp).eventually_lt (heightScale δ dp) (one_div_pos.mpr dp)
  have degreeBound := ((ActualFieldDegree.scale dp).1).eventually (gt_mem_nhds du)
  filter_upwards [gap,degreeBound,PhysicalAuxiliaryLatticeTail.noiseDominates δ 1 6 dp (by norm_num) (by norm_num),
    scaleTop.eventually_gt_atTop 0,lamTop.eventually_ge_atTop 2,workTop.eventually_gt_atTop 0,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_gt_atTop 0] with N h deg noiseH xp lamBound wp mp
  let n := degree δ N
  have dn : 3≤n := (rounding _).2.1
  have nr : (3:ℝ)≤n := by exact_mod_cast dn
  have n0 : 0≤(n:ℝ) := Nat.cast_nonneg _
  have dL := (div_lt_div_iff_of_pos_right wp).mp h
  have m0 : 0<(height δ N:ℝ) := Nat.cast_pos.mpr mp
  have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have l8 : log 8≤3 := by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num only [Nat.cast_ofNat];linarith only [l2]
  have dH : (n:ℝ)≤H N := ((div_lt_iff₀ xp).mp deg).le.trans (by
    change 2*rootScale N≤rootScale N*lam N
    rw [mul_comm];exact mul_le_mul_of_nonneg_left lamBound xp.le)
  constructor
  · apply Nat.cast_le.mp ((log_le_log_iff (by positivity : 0<((2^n:ℕ):ℝ)) m0).mp ?_)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact (mul_le_mul_of_nonneg_left l2 n0).trans ((mul_one _).le.trans dL.le)
  · let b := (n:ℝ)+1
    let c := (n:ℝ)+3
    have bp : 0<b := by dsimp [b];positivity
    have cp : 0<c := by dsimp [c];positivity
    have sp : 0<(noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    apply (log_le_log_iff (mul_pos (mul_pos (by norm_num : (0:ℝ)<8) bp) cp) sp).mp
    change log (8*b*c)≤_
    rw [log_mul (mul_pos (by norm_num) bp).ne' cp.ne',log_mul (by norm_num : (8:ℝ)≠0) bp.ne']
    have h₁ := log_le_sub_one_of_pos bp
    have h₂ := log_le_sub_one_of_pos cp
    dsimp only [b,c] at h₁ h₂ ⊢
    exact (by linarith only [h₁,h₂,l8,nr,dH] :
      log 8+log ((n:ℝ)+1)+log ((n:ℝ)+3)≤6*H N).trans noiseH.1

theorem sampled (δ : ℝ) (dp : 0<δ) (du : δ<2) :
    ∀ᶠ N : ℕ in atTop,∀Q∈fieldPrimes (height δ N),(N:ℝ)/(Q:ℝ)^(degree δ N)≤height δ N := by
  filter_upwards [scales δ dp du,eventually_gt_atTop (0:ℕ)] with N scale np
  intro Q hQ
  let n := degree δ N
  let M := height δ N
  let Z := (N:ℝ)^(1/(n:ℝ))
  have d3 : 3≤n := (rounding _).2.1
  have dr : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega : 0<n)
  have qr : 0<(Q:ℝ) := Nat.cast_pos.mpr (fieldPrimeData hQ).1.pos
  have zr : 0<Z := rpow_pos_of_pos (Nat.cast_pos.mpr np) _
  have fq := Nat.lt_floor_add_one Z
  change Z<(M:ℝ)+1 at fq
  have low : 3*M/4<Q := (fieldPrimeData hQ).2.1
  have mq : (M:ℝ)+1≤2*Q := by exact_mod_cast (by omega : M+1≤2*Q)
  have zn : Z^n=N := by
    rw [←rpow_natCast]
    dsimp only [Z]
    rw [←rpow_mul (Nat.cast_nonneg N),one_div_mul_cancel dr.ne',rpow_one]
  have price := pow_le_pow_left₀ zr.le (fq.le.trans mq) n
  rw [zn,mul_pow] at price
  have power : (2:ℝ)^n≤M := by exact_mod_cast scale.1
  exact (div_le_iff₀ (pow_pos qr n)).mpr (price.trans (mul_le_mul_of_nonneg_right power (pow_nonneg qr.le _)))

theorem center (δ : ℝ) (dp : 0<δ) (du : δ<2) : ∀ᶠ N : ℕ in atTop,∀(q y V Q r : ℕ) (c e : ℕ→ℤ) (s : ZMod q) (v : ℕ×ℕ),
    0<q → Q∈fieldPrimes (height δ N) → r∈offsets (height δ N) → PointData q y (height δ N) V Q r s v →
    homogeneous c (degree δ N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤degree δ N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤e j ∧ e j≤1) →
    |((homogeneous (corrected Q r c e) (degree δ N) (v.1:ℤ) (v.2:ℤ):ℤ):ℝ)/(q:ℝ)|≤
      AuxiliaryPointDensity.radius δ N q Q r v/2 := by
  filter_upwards [scales δ dp du,sampled δ dp du,eventually_gt_atTop (0:ℕ)] with N scale roots np
  intro q y V Q r c e s v qp hQ hr vv anchor digits bits
  let n := degree δ N
  let M := height δ N
  let h := (FifthSourceUnit.step Q r v).natAbs
  let b := (v.2:ℝ)
  let K := ((n:ℝ)+1)*((n:ℝ)+3)
  let S := (noise N:ℝ)
  let row := ‖EvaluationPlane.row n ((v.1:ℝ)/v.2)‖
  have b0 : 0<b := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt vv.below)
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have n0 : 0≤(n:ℝ) := Nat.cast_nonneg _
  have h0 : 0≤(h:ℝ) := Nat.cast_nonneg _
  have sp : 0≤S := Nat.cast_nonneg _
  have k0 : 0≤K := mul_nonneg (add_nonneg n0 (by norm_num)) (add_nonneg n0 (by norm_num))
  have d3 : 3≤n := (rounding _).2.1
  have db : b^n=b^(n-1)*b := by nth_rw 1 [show n=(n-1)+1 by omega];rw [pow_succ]
  have r1 : 1≤row := FifthHighEndpoint.rowLower (by omega : 0<n) _
  have hh : h=2*FifthSourceIdealPair.rationalHeight Q r v := by
    rw [show h=(FifthSourceUnit.step Q r v).natAbs from rfl,stepHeight vv,Int.natAbs_mul];rfl
  have root : M*v.2≤8*h := by
    rw [hh]
    have a := Nat.mul_le_mul_left M (denominatorLe vv.denominator)
    have l : M*V≤16*FifthSourceIdealPair.rationalHeight Q r v := vv.heightLower
    omega
  have width : (M:ℝ)*b≤8*h := by dsimp only [b];exact_mod_cast root
  have cap := parityHeight c e n N r Q M (fieldPrimeData hQ).1.pos (offsetLt hQ hr).le
    (fieldPrimeData hQ).2.2 (roots Q hQ) anchor digits bits
  have magnitude := boxValue (corrected Q r c e) n (v.1:ℝ) b (((n:ℝ)+3)*M) b0
    (by rw [abs_of_nonneg (Nat.cast_nonneg v.1 : (0:ℝ)≤v.1)];dsimp only [b];exact_mod_cast vv.below.le) cap
  rw [abs_div,abs_of_pos q0,castHom,Int.cast_natCast,Int.cast_natCast]
  have n1 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr np)
  have n11 : 1≤(N.size:ℝ)^11 := one_le_pow₀ (n := _) n1
  have R4 : 1≤4*(N.size:ℝ)^11*row := by nlinarith only [n11,r1,mul_nonneg (sub_nonneg.mpr n11) (sub_nonneg.mpr r1)]
  have raw : K*((M:ℝ)*b)≤S*h := ((mul_le_mul_of_nonneg_left width k0).trans_eq
    (by dsimp only [K];ring : K*(8*(h:ℝ))=(8*((n:ℝ)+1)*((n:ℝ)+3))*h)).trans (mul_le_mul_of_nonneg_right scale.2 h0)
  have rhs : AuxiliaryPointDensity.radius δ N q Q r v/2=
      (S*h*b^(n-1)*(4*(N.size:ℝ)^11*row))/q := by
    dsimp only [AuxiliaryPointDensity.radius,outer,S,b,n,row,h];ring
  rw [rhs]
  apply div_le_div_of_nonneg_right _ q0.le
  calc
    _ ≤ ((n:ℝ)+1)*(((n:ℝ)+3)*M)*b^n := magnitude
    _ = K*(M*b)*b^(n-1) := by rw [db];dsimp only [K];ring
    _ ≤ S*h*b^(n-1) := mul_le_mul_of_nonneg_right raw (pow_nonneg b0.le _)
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (mul_nonneg sp h0) (pow_nonneg b0.le _)) R4

end PhysicalAuxiliaryBaseCenter
#print axioms PhysicalAuxiliaryBaseCenter.center
