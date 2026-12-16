module

public import TiltedPhysicalPrefix

@[expose] public section

/-! Astra 6.2. The physical divided-interval to prefix theorem for actual
smooth integers. Its only analytic hypothesis is ordinary RH. -/
noncomputable section
namespace PhysicalSmoothWindow
open Real Filter DyadicSaddle SmoothRatios TiltedPrimeBand TiltedLimits TiltedUnweight TiltedIntervalMass
open TiltedPhysicalDensity TiltedLocalCount TiltedPrefix TiltedPhysicalPrefix
open scoped Classical Topology

def constant := 4*(TiltedCentralScale.errorConst+42)+128
def precision (u : ℝ) := constant*(L u)^12/u

theorem tolerable : ∀ᶠ u : ℝ in atTop,tolerance u≤1/2 := by
  let K := TiltedCentralScale.errorConst+42
  filter_upwards [polylog (4*K) 12 (by norm_num : (0:ℝ)<1),eventually_ge_atTop (48:ℝ)] with u h hu
  rw [Real.rpow_one,mul_assoc] at h
  have up : 0<u := by linarith only [hu]
  change K*(L u)^12/u+9/u+3/u≤1/2
  rw [←add_div,←add_div,div_le_iff₀ up]
  have a : K*(L u)^12≤u/4 := (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by rwa [mul_comm])
  have b : (12:ℝ)≤u/4 := (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by norm_num;exact hu)
  linarith only [a,b,show u/4+u/4=(1/2)*u by ring]

theorem ledger {N V B H E τ δ : ℝ} (hp : 0<H) (ez : 0≤E) (tz : 0≤τ) (dz : 0≤δ)
    (tol : τ≤1/2) (vmax : V≤H) (vmin : H-V≤H*δ)
    (counted : |N-V|≤V*E) (prefixBd : |B-H|≤H*τ) :
    |N-B|≤B*(2*(E+δ+τ)) := by
  have half := mul_le_mul_of_nonneg_left tol hp.le
  have lo := (abs_le.mp prefixBd).1
  have cover : H≤2*B := by linarith only [half,lo]
  have mid : |V-H|≤H*δ := by rw [abs_of_nonpos (sub_nonpos.mpr vmax)];linarith only [vmin]
  have tri := (abs_add_le (N-V) (V-H)).trans (add_le_add (counted.trans (mul_le_mul_of_nonneg_right vmax ez)) mid)
  rw [sub_add_sub_cancel] at tri
  have tri₂ := (abs_add_le (N-H) (H-B)).trans (add_le_add tri (by rwa [abs_sub_comm] : |H-B|≤H*τ))
  rw [sub_add_sub_cancel] at tri₂
  have pay := mul_le_mul_of_nonneg_right cover (add_nonneg (add_nonneg ez dz) tz)
  nlinarith only [tri₂,pay]

theorem logLength {r β u : ℝ} (rp : 0<r) (r1 : r≤1/u) (bo : β≤1) :
    β*Real.log (1+r)≤r ∧ r-β*Real.log (1+r)≤r*((1-β)+1/u) := by
  let w := Real.log (1+r)
  have pr : 0<1+r := by linarith only [rp]
  have wp : 0<w := Real.log_pos (by linarith only [rp])
  have h := Real.log_le_sub_one_of_pos pr
  have hi : w≤r := by dsimp only [w];linarith only [h]
  have inv := Real.log_le_sub_one_of_pos (inv_pos.mpr pr)
  rw [Real.log_inv,inv_eq_one_div] at inv
  have one : r/(1+r)=1-1/(1+r) := by field_simp [pr.ne'] <;> ring
  have lower : r/(1+r)≤w := by rw [one];dsimp only [w];linarith only [inv]
  have b : r*(1-r)≤w := ((le_div_iff₀ pr).mpr (by nlinarith only [mul_nonneg (sq_nonneg r) rp.le])).trans lower
  have dw : r-w≤r*(1/u) := by nlinarith only [b,mul_le_mul_of_nonneg_left r1 rp.le]
  have toll := (mul_le_of_le_one_left (sub_nonneg.mpr hi) bo).trans dw
  exact ⟨(mul_le_of_le_one_left wp.le bo).trans hi,by nlinarith only [toll]⟩

theorem fromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e : ℕ) (r J : ℝ),64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      let x := Real.exp (u*Y)
      let β := saddle e (u*Y)
      let A := Ψ y ((1+r)*x*Real.exp (-J))-Ψ y (x*Real.exp (-J))
      let B := r*Ψ y x*Real.exp (-β*J)
      u≤Y → Y≤u^4 → Real.exp (-(eta u))≤r → r≤1/u → |J|≤Y*(L u)^5 →
      0<B ∧ |A-B|≤B*precision u := by
  filter_upwards [TiltedLocalCount.fromRH rh,TiltedPhysicalPrefix.fromRH rh,TiltedPhysicalBand.parameters,
    tolerable] with u localCount prefixBd par tol
  obtain ⟨ul,l1,slow⟩ := par
  have up : 0<u := by linarith only [ul]
  intro e r J wide y Y x β A B uy yu r0 r1 Jb
  let t := u*Y
  let s := Real.sqrt (curvature y β)
  let w := Real.log (1+r)
  let l := t-J
  have yp := up.trans_le uy
  have rp := (Real.exp_pos _).trans_le r0
  obtain ⟨bb,bo,sad⟩ := saddleAt e wide ul slow uy
  have bp : 1/2≤β := by linarith only [bb]
  have bpos : 0<β := by linarith only [bp]
  have cv : 0<curvature y β := (show 0<u*Y^2/128 by positivity).trans_le (steep e wide u β ul bp bo sad).2
  have sp : 0<s := Real.sqrt_pos.mpr cv
  have shift := Real.exp_pos (-β*J)
  let g := target y β s t
  let H := r*g*Real.exp (-β*J)
  let V := reference y β l w s
  have gp : 0<g := targetPos y bpos sp t
  have Hp : 0<H := mul_pos (mul_pos rp gp) shift
  have ru := logLength rp r1 bo
  have R : V=(β*w)*(g*Real.exp (-β*J)) := by
    change multiple y β (t-J)*(w*scale s)=_
    rw [sub_eq_add_neg,shiftM]
    dsimp only [g,target];rw [neg_mul,mul_neg];field_simp [bpos.ne'] <;> ring
  have Hiden : H=r*(g*Real.exp (-β*J)) := mul_assoc _ _ _
  have Vmax : V≤H := by rw [R,Hiden];exact mul_le_mul_of_nonneg_right ru.1 (mul_pos gp shift).le
  have Vmin : H-V≤H*((1-β)+1/u) := by
    have bound := mul_le_mul_of_nonneg_right ru.2 (mul_pos gp shift).le
    rw [Hiden,R,←sub_mul]
    exact bound.trans_eq (by ring)
  have prob := localCount e β r J wide uy yu bp bo sad Jb r0 r1
  have id₀ : Real.exp l=x*Real.exp (-J) := by dsimp only [l,t,x];rw [sub_eq_add_neg,Real.exp_add]
  have id₁ : Real.exp (l+w)=(1+r)*x*Real.exp (-J) := by
    rw [Real.exp_add,id₀,show Real.exp w=1+r from Real.exp_log (by linarith only [rp])];ring
  change |count y l (l+w)-V|≤V*error u at prob
  unfold count at prob;rw [id₁,id₀] at prob
  have pre := prefixBd e β r wide uy yu bp bo sad r0 r1
  change |Ψ y x-g|≤g*tolerance u at pre
  have scale0 := mul_nonneg rp.le shift.le
  have p := mul_le_mul_of_nonneg_left pre scale0
  rw [←abs_of_nonneg scale0,←abs_mul,abs_of_nonneg scale0] at p
  have paid : |B-H|≤H*tolerance u := by
    convert p using 1
    · congr 1;dsimp only [B,H];ring
    · dsimp only [H];ring
  have bp' : 0<B := mul_pos (mul_pos rp (positive (Real.one_le_exp (mul_nonneg up.le yp.le)))) shift
  have ez := errorNonneg up
  have tz : 0≤tolerance u := add_nonneg ez (by positivity)
  have dz : 0≤(1-β)+1/u := add_nonneg (sub_nonneg.mpr bo) (one_div_nonneg.mpr up.le)
  have out := ledger Hp ez tz dz tol Vmax Vmin prob paid
  have price := (steep e wide u β ul bp bo sad).1
  change (1-β)*Y≤32*L u at price
  have flat : (1-β)≤32*L u/u := (le_div_iff₀ up).mpr ((mul_le_mul_of_nonneg_left uy (sub_nonneg.mpr bo)).trans price)
  have pow : L u≤(L u)^12 := by simpa using pow_le_pow_right₀ l1 (by decide : 1≤12)
  have grow := one_le_pow₀ (n := 12) l1
  refine ⟨bp',out.trans (mul_le_mul_of_nonneg_left ?_ bp'.le)⟩
  let P := (L u)^12/u
  let K := TiltedCentralScale.errorConst+42
  have uinv : 1/u≤P := div_le_div_of_nonneg_right grow up.le
  have Ldiv : L u/u≤P := div_le_div_of_nonneg_right pow up.le
  have bs : 1-β≤32*P := flat.trans (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left Ldiv (by norm_num : (0:ℝ)≤32))
  have pz : 0≤P := div_nonneg (pow_nonneg (zero_le_one.trans l1) _) up.le
  calc
    _ = 4*(K*P)+44*(1/u)+2*(1-β) := by dsimp only [tolerance,error,budget,P,K];ring
    _ ≤ 4*(K*P)+44*P+2*(32*P) := add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_left uinv (by norm_num : (0:ℝ)≤44)) _)
      (mul_le_mul_of_nonneg_left bs (by norm_num))
    _ ≤ (4*K+128)*P := by nlinarith only [pz]
    _ = _ := by dsimp only [K,P,precision,constant];ring

end PhysicalSmoothWindow
#print axioms PhysicalSmoothWindow.fromRH
