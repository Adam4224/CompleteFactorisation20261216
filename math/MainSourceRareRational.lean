module

public import MainRoutedOwnTail

@[expose] public section

/-! Astra 6.2. Original probability and original squared population
of all deficient source environments at every fixed exponential price. -/
noncomputable section
namespace MainSourceRareRational
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedOwn FifthOwnRationalPopulation
open scoped Classical BigOperators Topology
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500

theorem original (rh : RiemannHypothesis) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀(win : Fin 5) (p : ℕ),Tagged N win p →
    let M:=fieldHeight N
    let V:=sourceWidth N win
    let y:=rationalCutoff N
    let J:=ShortDescent.angleBins N
    let m:=reference y M V p
    let B:=bad J y M V p
    0<m ∧ badChance J y M V p≤exp (-(K*H N)) ∧
      originalMean M (fun Q r=>if B Q r then ((points y M V p Q r).card:ℝ)^2 else 0)≤exp (-(K*H N))*m^2 ∧
      originalMean M (fun Q r=>((points y M V p Q r).card:ℝ)^2)≤10*m^2 := by
  filter_upwards [originalPopulation rh,relativeResidual rh,OriginalWeightedExcess.meshPrices 0 0 1
    (by norm_num) (by norm_num) (by norm_num),scaleTop.eventually_ge_atTop (12000*(K+5)),
    timeTop.eventually_ge_atTop 50,workTop.eventually_ge_atTop 0] with N all raw mesh scale hp wp
  intro win p tag M V y J m B
  let Δ:=paidError y M V p
  let t:=exp (-workScale N/12000)
  let τ:=exp (-(K*H N))
  have jb : (J:ℝ)≤exp (H N):=by
    have h : (J:ℝ)*exp (-H N)≤1:=by simpa only [zero_mul,add_zero,neg_zero,rpow_zero,neg_mul,one_mul] using! mesh.2.2
    rwa [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at h
  have j4 : (J:ℝ)^4≤exp (4*H N):=by simpa only [←exp_nat_mul,Nat.cast_ofNat] using pow_le_pow_left₀ (Nat.cast_nonneg J) jb 4
  have long : 12000*(K+5)*H N≤workScale N:=mul_le_mul_of_nonneg_right scale (by linarith only [hp])
  have big : 1≤exp (4*H N):=one_le_exp (by linarith only [hp])
  have spend : (34+8*(J:ℝ)^4)*t≤τ:=by
    have fac : 34+8*(J:ℝ)^4≤42*exp (4*H N):=by linarith only [j4,big]
    apply (mul_le_mul_of_nonneg_right fac (exp_pos _).le).trans
    dsimp only [t,τ]
    rw [mul_assoc,←exp_add,←exp_log (by norm_num : (0:ℝ)<42),←exp_add,exp_le_exp]
    nlinarith only [long,hp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<42)]
  have z:=all win p tag
  have mr : 0<m:=z.1
  have rel : Δ/m^2≤t:=raw win p tag
  have eU:=(div_le_iff₀ (sq_pos_of_pos mr)).mp rel
  have t1 : t≤1:=exp_le_one_iff.mpr (by linarith only [wp])
  have exc := z.2.2.2.2.1
  have mask:=z.2.2.1
  have mix:=z.2.2.2.1
  change _≤(4+(J:ℝ)^4)*Δ/m^2 at mask
  rw [mul_div_assoc] at mask
  refine ⟨mr,mask.trans ((mul_le_mul_of_nonneg_left rel (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (show 4+(J:ℝ)^4≤34+8*(J:ℝ)^4 by nlinarith only [pow_nonneg (Nat.cast_nonneg J : (0:ℝ)≤J) 4]) (exp_pos _).le).trans spend)),?_,?_⟩
  · apply exc.trans
    calc (34+8*(J:ℝ)^4)*Δ≤(34+8*(J:ℝ)^4)*(t*m^2):=mul_le_mul_of_nonneg_left eU (by positivity)
         _ = ((34+8*(J:ℝ)^4)*t)*m^2:=by ring
         _ ≤ _:=mul_le_mul_of_nonneg_right spend (sq_nonneg _)
  · have h:=mul_le_mul_of_nonneg_right t1 (sq_nonneg m)
    change _≤8*m^2+2*Δ at mix
    linarith only [mix,eU,h]
end MainSourceRareRational
#print axioms MainSourceRareRational.original
