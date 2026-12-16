module

public import MainPrivateCumulativeCharge

@[expose] public section

noncomputable section
namespace MainPrivateEntropyCost
open Filter Finset Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation MainRoutedSchedule
open MainPrivateCumulativeCharge
open MainPrivateScreenCharge (k)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 1800000

private theorem logBits :
    Tendsto (fun N : ℕ => log (N.size.size:ℝ)/lam N) atTop (𝓝 0) := by
  let b (N : ℕ) := (N.size.size:ℝ)
  have top : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop)
  have ratio : Tendsto (fun N => log (b N)/(b N)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp top
  have c : Tendsto (fun N => b N/lam N) atTop (𝓝 (1/log 2)) := by
    have v := InputDegreeScale.secondBits.div_const (log 2)
    apply v.congr'
    filter_upwards [lamTop.eventually_gt_atTop 0] with N hn
    dsimp only [b]
    field_simp [hn.ne',(log_pos (by norm_num : (1:ℝ)<2)).ne']
  have v:=ratio.mul c
  rw [zero_mul] at v
  apply v.congr'
  filter_upwards [top.eventually_gt_atTop 0,lamTop.eventually_gt_atTop 0] with N hp hl
  change log (b N)/b N*(b N/lam N)=log (b N)/lam N
  field_simp [hp.ne',hl.ne']

private theorem normalizedRank :
    Tendsto (fun N : ℕ => rankCost N/lam N) atTop (𝓝 0) := by
  have v:= (lamTop.inv_tendsto_atTop.const_mul (log 16384)).add (logBits.const_mul 2)
  rw [mul_zero,mul_zero,zero_add] at v
  apply v.congr'
  filter_upwards with N
  change log 16384*(lam N)⁻¹+2*(log (N.size.size:ℝ)/lam N)=
    (log 16384+2*log (N.size.size:ℝ))/lam N
  ring

private theorem normalizedSize :
    Tendsto (fun N : ℕ => log (N.size:ℝ)/H N) atTop (𝓝 0) := by
  have v:=InputDegreeScale.secondLog.mul scaleTop.inv_tendsto_atTop
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards with N
  change log (N.size:ℝ)/lam N*(rootScale N)⁻¹=log (N.size:ℝ)/(rootScale N*lam N)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

def budget (N : ℕ) :=
  log (1024*3^5)/H N + 12*(log (N.size:ℝ)/H N) + entropy N/H N +
    ∑ j : Fin 5,(k N j:ℝ)/rootScale N*(rankCost N/lam N)

theorem predicted : Tendsto budget atTop (𝓝 (1077/1375:ℝ)) := by
  have const : Tendsto (fun N => log (1024*3^5)/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero] using timeTop.inv_tendsto_atTop.const_mul (log (1024*3^5))
  have v : Tendsto (fun N => ∑ j : Fin 5, (k N j:ℝ)/rootScale N*(rankCost N/lam N)) atTop (𝓝 0) := by
    have each (j : Fin 5) := (MainPrivateEntropyLimit.countScale j).mul normalizedRank
    simpa only [mul_zero,sum_const_zero] using tendsto_finsetSum (univ : Finset (Fin 5)) (fun j _ => each j)
  have h := ((const.add (normalizedSize.const_mul 12)).add MainPrivateEntropyLimit.totalEntropy).add v
  simpa only [budget,entropy,mul_zero,zero_add,add_zero] using! h

theorem coefficient (η : ℝ) (pos : 0<η) :
    ∀ᶠ N : ℕ in atTop, log (MainPrivateScreenPrice.cost N:ℝ) ≤ (1077/1375+η)*H N := by
  have upper := predicted.eventually (gt_mem_nhds (show (1077/1375:ℝ)<1077/1375+η by linarith))
  filter_upwards [logBound,timeTop.eventually_gt_atTop 0,upper] with N cost time cap
  have norm := div_le_div_of_nonneg_right cost time.le
  have price : log (MainPrivateScreenPrice.cost N:ℝ)/H N≤budget N := by
    apply norm.trans_eq
    unfold budget
    simp only [add_div,Finset.sum_div,mul_div_assoc]
    congr 1
    apply sum_congr rfl
    intro j _
    change (k N j:ℝ)*(rankCost N/(rootScale N*lam N)) = _
    ring
  exact (div_le_iff₀ time).mp (price.trans cap.le)

end MainPrivateEntropyCost
#print axioms MainPrivateEntropyCost.coefficient
