module

public import ShortScoreDenominator
public import RoundedScoreCutoffs
public import PhysicalDeterminantPrices

@[expose] public section

/-! Astra 6.2. The rounded determinant-tail prices at the fifth source. -/

noncomputable section
namespace FifthScoreTail
open Filter Real IntegerInputScales ShortScoreDenominator ScaleUnitSieve
open scoped Topology

private theorem scales (A B c : ℝ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    1≤R N ∧ R N≤H N ∧ A*R N≤H N ∧ B*(H N*R N)≤c*W N := by
  have growth := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<61/300)).comp Dtop
  filter_upwards [geometry,growth.eventually_ge_atTop (max (max 1 A) (B/c))] with N geo top
  have dp : 0<D N := zero_lt_one.trans_le geo.1
  let G := (D N)^(61/300:ℝ)
  have g1 : 1≤G := (le_max_left 1 A).trans ((le_max_left _ _).trans top)
  have ga : A≤G := (le_max_right 1 A).trans ((le_max_left _ _).trans top)
  have gb : B/c≤G := (le_max_right _ _).trans top
  have r1 : 1≤R N := one_le_rpow geo.1 (by norm_num)
  have r0 := zero_le_one.trans r1
  have gainH : G*R N=(D N)^(1/3:ℝ) := by
    dsimp [G,R]
    rw [←rpow_add dp]
    norm_num
  have gainW : G*(H N*R N)=W N := by
    unfold H W
    rw [show G*((D N)^(1/3:ℝ)*lam N*R N)=(G*R N)*(D N)^(1/3:ℝ)*lam N by ring,
      gainH,←rpow_add dp]
    norm_num
  have powerH : (D N)^(1/3:ℝ)≤H N := by
    unfold H
    exact le_mul_of_one_le_right (rpow_nonneg dp.le _) geo.2.1
  have rH : R N≤H N := by
    rw [←one_mul (R N)]
    exact (mul_le_mul_of_nonneg_right g1 r0).trans (gainH.le.trans powerH)
  have width := mul_le_mul_of_nonneg_right ((div_le_iff₀ cp).mp gb)
    (mul_nonneg (r0.trans rH) r0)
  rw [mul_comm G c,mul_assoc,gainW] at width
  exact ⟨r1,rH,(mul_le_mul_of_nonneg_right ga r0).trans (gainH.le.trans powerH),width⟩

/-- The head and edge price tests at the actual rounded fifth-source cutoff. -/
theorem prices (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ h len : ℕ, 0<h → 0<len → c*W N≤log ((len:ℝ)/h) →
    0<z N ∧ 0<U N ρ ∧ 0<tau (z N) ∧
    1/(z N:ℝ)≤exp (-(80*R N)) ∧ (h:ℝ)/len≤exp (-(80*R N)) ∧
    (2*ρ*H N+80*R N)+log 4+SmoothEuler.tiltConstant 1*log (1+1/tau (z N))
      ≤tau (z N)*log (U N ρ:ℝ) ∧
    (U N ρ:ℝ)*z N*((h:ℝ)/len)≤exp (-(2*ρ*H N+80*R N))/4 := by
  let T := SmoothEuler.tiltConstant 1
  let B := 2*ρ+1085+2004*(4*ρ+100)
  filter_upwards [scales (3+1002*T) B c cp] with N scale
  obtain ⟨r1,rH,headBudget,widthBudget⟩ := scale
  have r0 := zero_le_one.trans r1
  have h1 := r1.trans rH
  have h0 := r0.trans rH
  intro h len hp lp width
  let Q := log (2*(z N:ℝ))
  have t0 : 0≤T := div_nonneg (exp_pos _).le baselinePos.le
  obtain ⟨zp,zlo,zhi⟩ := RoundedScoreCutoffs.ceilLog (mul_nonneg (by norm_num : (0:ℝ)≤1000) r0)
  change 0<z N at zp
  change 1000*R N≤log (z N:ℝ) at zlo
  change log (z N:ℝ)≤1000*R N+log 2 at zhi
  have zpos : 0<(z N:ℝ) := Nat.cast_pos.mpr zp
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l2hi := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have l4hi := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have Qeq : Q=log 2+log (z N:ℝ) := log_mul (by norm_num) zpos.ne'
  have Qp : 0<Q := by linarith only [Qeq,l2,zlo,r1]
  have Qhi : Q≤1002*R N := by linarith only [Qeq,zhi,l2hi,r1]
  have τp : 0<tau (z N) := one_div_pos.mpr Qp
  have factorNonneg : 0≤4*ρ+100 := by linarith only [ρ0]
  have base : 0≤logU N ρ := mul_nonneg (mul_nonneg factorNonneg (add_nonneg h0 r0)) Qp.le
  obtain ⟨Up,Ulo,Uhi⟩ := RoundedScoreCutoffs.ceilLog base
  change 0<U N ρ at Up
  change (4*ρ+100)*(H N+R N)*Q≤log (U N ρ:ℝ) at Ulo
  change log (U N ρ:ℝ)≤(4*ρ+100)*(H N+R N)*Q+log 2 at Uhi
  have ul : log (U N ρ:ℝ)≤2004*(4*ρ+100)*(H N*R N)+1 := by
    have first := mul_le_mul_of_nonneg_left (show H N+R N≤2*H N by linarith only [rH]) factorNonneg
    have both := mul_le_mul first Qhi Qp.le (mul_nonneg factorNonneg (by positivity : 0≤2*H N))
    calc
      _ ≤ (4*ρ+100)*(2*H N)*(1002*R N)+1 := by linarith only [Uhi,both,l2hi]
      _ = _ := by ring
  have overhead : log 4+T*log (1+1/tau (z N))≤H N := by
    have inverse : 1/tau (z N)=Q := by simp [tau,Q,one_div]
    rw [inverse]
    have logBound := log_le_sub_one_of_pos (by linarith only [Qp] : 0<1+Q)
    have times := mul_le_mul_of_nonneg_left (show log (1+Q)≤1002*R N by linarith only [logBound,Qhi]) t0
    linarith only [headBudget,l4hi,r1,times,show (3+1002*T)*R N=3*R N+T*(1002*R N) by ring]
  have head : (2*ρ*H N+80*R N)+log 4+T*log (1+1/tau (z N))≤tau (z N)*log (U N ρ:ℝ) := by
    have basePrice : (2*ρ*H N+80*R N)+log 4+T*log (1+1/tau (z N))≤(4*ρ+100)*(H N+R N) := by
      nlinarith only [overhead,mul_nonneg ρ0 h0,mul_nonneg ρ0 r0,h0,r0]
    rw [tau,one_div_mul_eq_div]
    exact (le_div_iff₀ Qp).mpr ((mul_le_mul_of_nonneg_right basePrice Qp.le).trans Ulo)
  have hHR : H N≤H N*R N := le_mul_of_one_le_right h0 r1
  have rHR : R N≤H N*R N := le_mul_of_one_le_left r0 h1
  have hr1 := h1.trans hHR
  have exponentBound : 2*ρ*H N+80*R N≤(2*ρ+80)*(H N*R N) := by
    nlinarith only [mul_le_mul_of_nonneg_left hHR (mul_nonneg (by norm_num : (0:ℝ)≤2) ρ0),rHR]
  have zLogBound : log (z N:ℝ)≤1001*(H N*R N) := by linarith only [zhi,l2hi,rHR,hr1]
  have edgeWidth : log 4+(2*ρ*H N+80*R N)+log (z N:ℝ)+log (U N ρ:ℝ)≤log ((len:ℝ)/h) := by
    calc
      _ ≤ B*(H N*R N) := by dsimp only [B];nlinarith only [l4hi,hr1,exponentBound,zLogBound,ul]
      _ ≤ _ := widthBudget.trans width
  have edge := RoundedScoreCutoffs.endpoint h len (z N) (U N ρ) hp lp zp Up edgeWidth
  have zReciprocal : 1/(z N:ℝ)≤exp (-(80*R N)) := by
    rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    exact (exp_le_exp.mpr (show 80*R N≤log (z N:ℝ) by linarith only [zlo,r0])).trans_eq (exp_log zpos)
  have widthPrice : 80*R N≤log ((len:ℝ)/h) := by
    linarith only [edgeWidth,log_nonneg (by norm_num : (1:ℝ)≤4),mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) ρ0) h0,
      log_natCast_nonneg (z N),log_natCast_nonneg (U N ρ)]
  have mesh : (h:ℝ)/len≤exp (-(80*R N)) := by
    have hp' : 0<(h:ℝ) := Nat.cast_pos.mpr hp
    have lp' : 0<(len:ℝ) := Nat.cast_pos.mpr lp
    apply (log_le_iff_le_exp (div_pos hp' lp')).mp
    rw [log_div hp'.ne' lp'.ne']
    rw [log_div lp'.ne' hp'.ne'] at widthPrice
    linarith only [widthPrice]
  exact ⟨zp,Up,τp,zReciprocal,mesh,head,edge⟩

/-- The reciprocal, endpoint mesh, and complete determinant tail have paid
their fifth-source exponential prices in the original integer cell. -/
theorem actual (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ h len : ℕ, 0<h → 0<len → c*W N≤log ((len:ℝ)/h) →
    1/(z N:ℝ)≤exp (-(80*R N)) ∧ (h:ℝ)/len≤exp (-(80*R N)) ∧
    DeterminantTransfer.tail (U N ρ) (z N) h len (tau (z N)) 1 ≤ exp (-(2*ρ*H N+80*R N)) := by
  filter_upwards [prices ρ c ρ0 cp] with N price
  intro h len hp lp width
  obtain ⟨_,Up,τp,reciprocal,mesh,head,edge⟩ := price h len hp lp width
  exact ⟨reciprocal,mesh,PhysicalDeterminantPrices.tail Up τp head edge⟩

end FifthScoreTail

#print axioms FifthScoreTail.prices
#print axioms FifthScoreTail.actual
