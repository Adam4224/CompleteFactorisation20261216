module

public import AuxiliaryPrintedScales

@[expose] public section

/-! Astra 6.2. Exact integer auxiliary heights and Gaussian radii.
Uniform envelopes retain the full leading constant at each fixed box. -/
noncomputable section
namespace AuxiliaryPrintedEndpoint
open Filter Real IntegerInputScales ActualFieldDegree AuxiliaryPrintedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open scoped Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 900000

def center (δ E : ℝ) (N : ℕ) := log (height δ N:ℝ)+(degree δ N:ℝ)*log (alphabet δ E N:ℝ)
def cost (δ K : ℝ) (N : ℕ) := ((degree δ N:ℝ)+5)*log 2+2*K*H N+log 8+
  11*log (N.size:ℝ)+log (noise N:ℝ)+(degree δ N:ℝ)
def outer (δ : ℝ) (N q h b : ℕ) (t : ℝ) :=
  8*(N.size:ℝ)^11*(noise N:ℝ)*h*(b:ℝ)^(degree δ N-1)*‖EvaluationPlane.row (degree δ N) t‖/q

theorem timeFraction : Tendsto (fun N => H N/workScale N) atTop (𝓝 0) := by
  apply scaleTop.inv_tendsto_atTop.congr'
  filter_upwards [scaleTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0] with N xp hp
  change (rootScale N)⁻¹=H N/(rootScale N*H N)
  field_simp [xp.ne',hp.ne']

theorem degFraction (δ : ℝ) (dp : 0<δ) :
    Tendsto (fun N => (degree δ N:ℝ)/workScale N) atTop (𝓝 0) := by
  have s := (scale dp).1.mul timeTop.inv_tendsto_atTop
  rw [mul_zero] at s
  exact s.congr fun N => by
    change ((degree δ N:ℝ)/rootScale N)*(H N)⁻¹=(degree δ N:ℝ)/(rootScale N*H N)
    ring

theorem centerScale (δ E : ℝ) (dp : 0<δ) (ep : 0<E) :
    Tendsto (fun N => center δ E N/workScale N) atTop (𝓝 (1/δ+δ*E)) := by
  have c := (heightScale δ dp).add ((scale dp).1.mul (alphabetScale δ E dp ep))
  exact c.congr fun N => by
    change log (height δ N:ℝ)/workScale N+
      ((degree δ N:ℝ)/rootScale N)*(log (alphabet δ E N:ℝ)/H N)=_
    dsimp only [center,workScale];ring

theorem costScale (δ K : ℝ) (dp : 0<δ) : Tendsto (fun N => cost δ K N/workScale N) atTop (𝓝 0) := by
  have inv := workTop.inv_tendsto_atTop
  have c := ((((((degFraction δ dp).add (inv.const_mul 5)).mul_const (log 2)).add
    (timeFraction.const_mul (2*K))).add (inv.const_mul (log 8))).add (logBitCost.const_mul 11)).add noiseCost
  have all := c.add (degFraction δ dp)
  simp only [mul_zero,zero_add,zero_mul,add_zero] at all
  exact all.congr fun N => by simp only [cost,Pi.inv_apply];ring

theorem endpoint {δ E K : ℝ} {N q h b p : ℕ} {t : ℝ} (np : 0<N)
    (mp : 0<height δ N) (qp : 0<q) (pp : 0<p) (hp : 0<h)
    (hL : (height δ N:ℝ)*(alphabet δ E N:ℝ)/8≤h)
    (hU : (h:ℝ)≤(height δ N:ℝ)*(alphabet δ E N:ℝ))
    (bL : (alphabet δ E N:ℝ)/2≤b) (bU : b≤alphabet δ E N)
    (t0 : 0≤t) (t1 : t≤1) (qU : log (q:ℝ)≤K*H N) (pU : log (p:ℝ)≤K*H N) :
    0<outer δ N q h b t/(p:ℝ) ∧
    |log (outer δ N q h b t/(p:ℝ))-center δ E N|≤cost δ K N := by
  let d := degree δ N
  let M := height δ N
  let V := alphabet δ E N
  let R := ‖EvaluationPlane.row d t‖
  have d3 : 3≤d := (rounding _).2.1
  have dp : 0<d := (by decide : 0<3).trans_le d3
  have dr : (1:ℝ)≤d := Nat.one_le_cast.mpr dp
  have m0 : 0<(M:ℝ) := Nat.cast_pos.mpr mp
  have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have b0 : 0<(b:ℝ) := (half_pos v0).trans_le bL
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have ns0 : 0<(noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have r1 : 1≤R := FifthHighEndpoint.rowLower dp t
  have rp := zero_lt_one.trans_le r1
  have ru := FifthHighEndpoint.rowUpper dp t0 t1
  have hlow := log_le_log (div_pos (mul_pos m0 v0) (by norm_num : (0:ℝ)<8)) hL
  have hhigh := log_le_log h0 hU
  rw [log_div (mul_pos m0 v0).ne' (by norm_num),log_mul m0.ne' v0.ne'] at hlow
  rw [log_mul m0.ne' v0.ne'] at hhigh
  have b1 := log_le_log (half_pos v0) bL
  rw [log_div v0.ne' (by norm_num)] at b1
  have b2 := log_le_log b0 (Nat.cast_le.mpr bU)
  have blo := mul_le_mul_of_nonneg_left b1 (sub_nonneg.mpr dr)
  have bhi := mul_le_mul_of_nonneg_left b2 (sub_nonneg.mpr dr)
  have rl := log_nonneg r1
  have rh := (log_le_log rp ru).trans (log_le_sub_one_of_pos (zero_lt_one.trans_le dr))
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l8 := log_nonneg (by norm_num : (1:ℝ)≤8)
  have ql := log_nonneg (Nat.one_le_cast.mpr qp)
  have pl := log_nonneg (Nat.one_le_cast.mpr pp)
  have jl := log_nonneg (Nat.one_le_cast.mpr (Nat.size_pos.mpr np))
  have nl := log_nonneg (Nat.one_le_cast.mpr (Nat.cast_pos.mp ns0))
  let X := outer δ N q h b t/(p:ℝ)
  have xp : 0<X := by
    dsimp only [X,outer]
    exact div_pos (div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos j0 11)) ns0) h0) (pow_pos b0 _)) rp) q0) p0
  have formula : log X=log 8+11*log (N.size:ℝ)+log (noise N:ℝ)+log (h:ℝ)+
      ((d:ℝ)-1)*log (b:ℝ)+log R-log (q:ℝ)-log (p:ℝ) := by
    have c1 := mul_pos (by norm_num : (0:ℝ)<8) (pow_pos j0 11)
    have c2 := mul_pos c1 ns0
    have c3 := mul_pos c2 h0
    have c4 := mul_pos c3 (pow_pos b0 (d-1))
    have c5 := mul_pos c4 rp
    change log (8*(N.size:ℝ)^11*(noise N:ℝ)*h*(b:ℝ)^(d-1)*R/q/p)=_
    rw [log_div (div_pos c5 q0).ne' p0.ne',log_div c5.ne' q0.ne',log_mul c4.ne' rp.ne',
      log_mul c3.ne' (pow_pos b0 _).ne',log_mul c2.ne' h0.ne',log_mul c1.ne' ns0.ne',
      log_mul (by norm_num) (pow_pos j0 11).ne',log_pow,log_pow,Nat.cast_sub dp,Nat.cast_one,Nat.cast_ofNat]
  refine ⟨xp,abs_le.mpr ⟨?_,?_⟩⟩ <;> dsimp only [center,cost] <;>
    dsimp only [d,M,V,R] at blo bhi hlow hhigh rh rl formula dr <;>
    rw [formula] <;>
    nlinarith only [hlow,hhigh,blo,bhi,rl,rh,dr,pl,ql,qU,pU,jl,nl,l2,l8,
      mul_nonneg (Nat.cast_nonneg (degree δ N):0≤(degree δ N:ℝ)) l2]

end AuxiliaryPrintedEndpoint
#print axioms AuxiliaryPrintedEndpoint.endpoint
