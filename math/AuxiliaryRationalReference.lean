module

public import AuxiliaryTaggedPopulation

@[expose] public section

/-! Astra 6.2. The rational mean reference at the auxiliary source and
at internal levels, with both imposed primes charged explicitly. -/
noncomputable section
namespace AuxiliaryRationalReference
open Filter Finset Real IntegerInputScales AuxiliaryPrintedScales AuxiliaryTaggedPopulation
open FifthIncoming FifthOwnRationalPopulation
open scoped Topology Classical
set_option maxRecDepth 7500
set_option maxHeartbeats 1200000

theorem alphTop (δ E : ℝ) (dp : 0<δ) (ep : 0<E) : Tendsto (alphabet δ E) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  have y := (alphabetScale δ E dp ep).eventually (lt_mem_nhds (half_lt_self ep))
  filter_upwards [y,timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (log ((a:ℝ)+1)/(E/2))] with N yL hp big
  have v0 : 0<(alphabet δ E N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ap : 0<(a:ℝ)+1 := by positivity
  have l := (div_le_iff₀ (half_pos ep)).mp big
  have u := (lt_div_iff₀ hp).mp yL
  have z := (log_le_log_iff ap v0).mp (by linarith only [l,u])
  exact Nat.cast_le.mp (show (a:ℝ)≤alphabet δ E N by linarith only [z])

theorem logDenCost (δ E ε : ℝ) (dp : 0<δ) (ep : 0<E) (small : 0<ε) :
    ∀ᶠ N : ℕ in atTop,log (8192*log (alphabet δ E N:ℝ))≤ε*H N := by
  have y := (alphabetScale δ E dp ep).eventually (gt_mem_nhds (lt_add_one E))
  have ll : Tendsto (fun N => log (H N)/H N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp timeTop
  have ep1 := zero_lt_one.trans_le (le_add_of_nonneg_left ep.le : 1≤E+1)
  let b := 8192*(E+1)
  have bp : 0<b := mul_pos (by norm_num) ep1
  have c : Tendsto (fun N => log b/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log b)
  have er := c.add ll
  rw [add_zero] at er
  filter_upwards [y,(alphTop δ E dp ep).eventually_gt_atTop 1,er.eventually (gt_mem_nhds small),
    timeTop.eventually_gt_atTop 0] with N yh v1 h hp
  have yb := (div_lt_iff₀ hp).mp yh
  have vl := log_pos (Nat.one_lt_cast.mpr v1)
  have cap : 8192*log (alphabet δ E N:ℝ)≤b*H N := by
    change _≤8192*(E+1)*H N
    linarith only [yb]
  have u := log_le_log (mul_pos (by norm_num) vl) cap
  rw [log_mul bp.ne' hp.ne'] at u
  change log b/H N+log (H N)/H N<ε at h
  rw [←add_div] at h
  exact u.trans ((div_lt_iff₀ hp).mp h).le

theorem finiteVolume {q p m V y : ℕ} {ρ : ℝ} (qp : 0<q) (pp : 0<p) (mp : 0<m)
    (vp : 1<V) (rp : 0≤ρ) (zp : 0<tops m V p)
    (A : (tops m V p:ℝ)*ρ/16≤(tagNumerators q y m V p).card)
    (B : (V:ℝ)/(32*log (V:ℝ))≤(keptDen V q p).card) :
    (V:ℝ)^2*ρ/(8192*(p:ℝ)*q*log (V:ℝ))≤reference q p y m V := by
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have vr : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<1).trans vp)
  have vl := log_pos (Nat.one_lt_cast.mpr vp)
  have lower := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (topLower m V p zp) rp) (by norm_num : (0:ℝ)≤16)).trans A
  have ab := mul_le_mul lower B (div_nonneg vr.le (mul_nonneg (by norm_num) vl.le)) (Nat.cast_nonneg _)
  have frac := div_le_div_of_nonneg_right ab (mul_nonneg qr.le mr.le)
  apply le_trans _ frac
  apply le_of_eq
  field_simp [mr.ne',pr.ne',qr.ne',vl.ne'] <;> ring

theorem actual (rh : RiemannHypothesis) (δ E δa A δr R Z ε : ℝ)
    (dp : 0<δ) (ep : 0<E) (da : 0<δa) (aa : 0<A) (dr : 0<δr) (rp : 0<R) (slack : 0<ε)
    (room : 1/δ/(3*A)<A) (budget : ℕ→ℝ) (budgetScale : Tendsto (fun N=>budget N/H N) atTop (𝓝 Z)) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → p≤alphabet δr R N →
    (q=1 ∨ q.Prime ∧ alphabet δa A N≤q) → log (p:ℝ)+log (q:ℝ)≤budget N →
    exp ((2*E-Z-1/δ/(3*A)-ε)*H N)≤
      reference q p (alphabet δa A N) (height δ N) (alphabet δ E N) := by
  let s := 1/δ/(3*A)
  let η := min (ε/8) ((A-s)/2)
  have eta : 0<η := lt_min (by positivity) (half_pos (sub_pos.mpr room))
  have etaU : η≤ε/8 := min_le_left _ _
  have posReserve : s+η<A := by have h := (min_le_right (ε/8) ((A-s)/2));dsimp only [η];linarith only [h,room]
  have num := numerator rh δ E δa A δr R η dp ep da aa dr rp eta posReserve
  have alph := alphTop δ E dp ep
  have lb := (alphabetScale δ E dp ep).eventually (lt_mem_nhds (show E-η<E by linarith only [eta]))
  have ub := budgetScale.eventually (gt_mem_nhds (lt_add_of_pos_right Z eta))
  filter_upwards [num,alph.eventually (den rh),alph.eventually_gt_atTop 1,
    (heightScale δ dp).eventually (lt_mem_nhds (one_div_pos.mpr dp)),
    timeTop.eventually_gt_atTop 0,lb,ub,logDenCost δ E η dp ep eta]
    with N nums dens v1 heightHigh hp vhigh sumhigh debt
  intro q p pp pcap cond budgetFits
  have qp : 0<q := cond.elim (fun e=>e ▸ (by decide)) (fun h=>h.1.pos)
  let V := alphabet δ E N
  let m := height δ N
  obtain ⟨zp,Avol⟩ := nums q p pp pcap cond
  have mp : 0<m := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    change 0<log (m:ℝ)/workScale N at heightHigh
    simp only [e,Nat.cast_zero,log_zero,zero_div,lt_self_iff_false] at heightHigh
  have ref := finiteVolume qp pp mp v1 (exp_pos _).le zp Avol (dens q p)
  apply le_trans _ ref
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have vr : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<1).trans v1)
  have vl := log_pos (Nat.one_lt_cast.mpr v1)
  have product : 8192*(p:ℝ)*q*log (V:ℝ)=(8192*log (V:ℝ))*((p:ℝ)*q) := by ring
  rw [product]
  apply (log_le_log_iff (exp_pos _) (div_pos (mul_pos (sq_pos_of_pos vr) (exp_pos _))
    (mul_pos (mul_pos (by norm_num) vl) (mul_pos pr qr)))).mp
  rw [log_exp,log_div (mul_pos (sq_pos_of_pos vr) (exp_pos _)).ne'
    (mul_pos (mul_pos (by norm_num) vl) (mul_pos pr qr)).ne',log_mul (sq_pos_of_pos vr).ne' (exp_pos _).ne',
    log_pow,Nat.cast_ofNat,log_exp,log_mul (mul_pos (by norm_num) vl).ne' (mul_pos pr qr).ne',log_mul pr.ne' qr.ne']
  have l := (lt_div_iff₀ hp).mp vhigh
  have u := (div_lt_iff₀ hp).mp sumhigh
  have e := mul_le_mul_of_nonneg_right etaU hp.le
  change (E-η)*H N<log (V:ℝ) at l
  change log (8192*log (V:ℝ))≤η*H N at debt
  change (2*E-Z-s-ε)*H N≤_
  nlinarith only [l,u,debt,e,budgetFits,mul_pos slack hp]

end AuxiliaryRationalReference
#print axioms AuxiliaryRationalReference.actual
