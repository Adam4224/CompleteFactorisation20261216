module

public import LateAuxiliaryWindow

@[expose] public section

/-! Astra 6.2. Parent and determinant bounds on the exact rounded late auxiliary rows. -/
noncomputable section
namespace PhysicalLateAuxiliaryScaleBounds
open Filter Real IntegerInputScales ActualFieldDegree AuxiliaryPrintedScales
open LateAuxiliarySchedule LateAuxiliaryMargins LateAuxiliaryDensity LateAuxiliaryWindow
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop workTop)
open OriginalUniformSignedScales (levelY)
open scoped Topology Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem ratios {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) :
    r.parent<7*r.child ∧ 2*r.width<10*r.child:=by
  have m:=LateAuxiliaryRows.all late r row
  obtain ⟨bp,dp,_⟩:=scalePos late r
  have t0:=bp.trans_le m.childLower
  have w0:=t0.trans m.room
  have dl : 1≤du j:=by unfold du;linarith only [(baseRange late).1]
  have a : (1:ℝ)/du j>0:=one_div_pos.mpr dp
  have bound:=(div_le_iff₀ t0).mp (ratioBounds late row).2
  have mul:=mul_le_mul_of_nonneg_right dl w0.le
  have rb : 0≤rationalLoss j:=by unfold rationalLoss;positivity
  have algebra : 0≤(1/du j+du j*r.width)/(3*r.child):=
    div_nonneg (add_nonneg a.le (mul_nonneg dp.le w0.le)) (mul_nonneg (by norm_num) t0.le)
  have zz : 0≤sourceTag r:=by dsimp only [sourceTag];split <;> first | exact t0.le | rfl
  have size:=m.mean
  unfold totalLoss at size
  have res:=(LateAuxiliaryRows.reservePos j).le
  constructor <;> nlinarith only [bound,mul,size,rb,algebra,zz,res,t0,a]

theorem actual {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) : ∀ᶠ N : ℕ in atTop,
    let Y:=levelY (exponent j r N)
    let V:=widthAt j r N
    let M:=fieldHeight j N
    (24/25:ℝ)*H N≤Y ∧ Y≤workScale N ∧
    (1:ℝ)≤fieldDegree j N ∧ (fieldDegree j N:ℝ)≤2048*rootScale N ∧
    parentAt j r N≤alphabet mainD 2048 N ∧
    (∀p : ℕ,0<p → p≤parentAt j r N → log (p:ℝ)≤7*Y) ∧
    (∀K : ℕ,0<K → K≤2*V^2 → log (K:ℝ)≤10*Y ∧ K≤N) ∧ M*V≤N := by
  let δ:=if r.source then mainD else du j
  have m:=LateAuxiliaryRows.all late r row
  obtain ⟨bp,dp,dc⟩:=scalePos late r
  have tp:=bp.trans_le m.childLower
  have wp:=tp.trans m.room
  have pp:=tp.trans m.drop
  have dpp : 0<δ:=by
    dsimp only [δ];split
    · norm_num [mainD]
    · exact dp
  have go:=ratios late row
  have beta:=alphabetScale (childD j r) r.child dc tp
  have alpha:=alphabetScale δ r.parent dpp pp
  have vs:=alphabetScale (du j) r.width dp wp
  have z : Tendsto (fun N=>log 2/H N) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log 2)
  have alphaCaps:=alpha.eventually_lt (beta.const_mul 7) go.1
  have logCaps:=(z.add (vs.const_mul 2)).eventually_lt (beta.const_mul 10) (by linarith only [go.2])
  filter_upwards [LateAuxiliaryWindow.scales late row,alphaCaps,logCaps,scaleTop.eventually_ge_atTop 10,
    timeTop.eventually_gt_atTop 0,workTop.eventually_gt_atTop 0,geometry,eventually_gt_atTop (0:ℕ)]
    with N limits caps logs large hp work geo np
  intro Y V M
  obtain ⟨yl,yh,d1,d2,cap,space⟩:=limits
  have pEq : parentAt j r N=alphabet δ r.parent N:=rfl
  have pc : log (parentAt j r N:ℝ)≤7*Y:=by
    rw [pEq]
    change log (alphabet δ r.parent N:ℝ)/H N<7*(Y/H N) at caps
    rw [←mul_div_assoc] at caps
    exact ((div_lt_div_iff_of_pos_right hp).mp caps).le
  have kc : log 2+2*log (V:ℝ)≤10*Y:=by
    change log 2/H N+2*(log (V:ℝ)/H N)<10*(Y/H N) at logs
    rw [←mul_div_assoc,←add_div,←mul_div_assoc] at logs
    exact ((div_lt_div_iff_of_pos_right hp).mp logs).le
  have lim : (fieldDegree j N:ℝ)≤2048*rootScale N:=d2.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [large]))
  refine ⟨yl,yh,d1,lim,cap,fun p pp pc' =>(log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr pc')).trans pc,?_,space⟩
  intro K kp capK
  have kr : 0<(K:ℝ):=Nat.cast_pos.mpr kp
  have vr : 0<(V:ℝ):=Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have v := log_le_log kr (show (K:ℝ)≤2*(V:ℝ)^2 by exact_mod_cast capK)
  rw [log_mul (by norm_num : (2:ℝ)≠0) (pow_ne_zero _ vr.ne'),log_pow] at v
  have kprice:=v.trans kc
  have bound:=(mul_le_mul_of_nonneg_left yh (by norm_num : (0:ℝ)≤10)).trans (mul_le_mul_of_nonneg_right large work.le)
  have id : rootScale N*workScale N=log (N:ℝ):=ShortDescent.workIdentity N (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
  rw [id] at bound
  exact ⟨kprice,Nat.cast_le.mp ((log_le_log_iff kr (Nat.cast_pos.mpr np)).mp (kprice.trans bound))⟩

end PhysicalLateAuxiliaryScaleBounds
#print axioms PhysicalLateAuxiliaryScaleBounds.actual
