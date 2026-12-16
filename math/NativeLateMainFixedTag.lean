module

public import NativeLateMainOwn
public import PhysicalSourceRationalCentre
public import MainRoutedOwnNative
public import NativeLateMainPhysicalWeights

@[expose] public section

/-! Astra 6.2. The fixed-tag rational points of each literal rounded
late main route and their original-law concentration. -/
noncomputable section
namespace NativeLateMainFixedTag

open Filter Real Finset FifthIncoming FifthWindowCase IntegerInputScales MainRoutedSchedule
open FifthOwnRationalPopulation NativeLateMainOwn PhysicalSourceRationalCentre
open NativeLateMainSchedule (sourceWidth childCeiling)
open FifthIncomingNormalization (M y)
open MainRoutedRational (lowEdge)
open scoped Classical Topology BigOperators
set_option maxRecDepth 15500
set_option maxHeartbeats 7100000

def rationalPoints (k N : ℕ) (j : Fin 5) (p Q r : ℕ) : Finset (ℕ×ℕ) :=
  points (rationalCutoff N) (fieldHeight N) (sourceWidth k N j) p Q r

private theorem rawNumeratorMono {q Q r e V : ℕ} (s : ZMod q) {A A' B : Finset ℕ}
    (sub : A⊆A') : RationalPointInverse.raw q Q r e V s A B⊆RationalPointInverse.raw q Q r e V s A' B := by
  intro v hv
  obtain ⟨base,mem,eval,phase⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨base,sub mem,eval,phase⟩

theorem pooled {k N p Q r s : ℕ} (i : Fin 5) (pp : p.Prime)
    (hp : p∈Ioc (2^(s-1)) (2^s)) :
    rationalPoints k N i p Q r⊆sourcePoints 1 (y N) (M N) (sourceWidth k N i) (lowEdge s) Q r (0:ZMod 1) := by
  simp only [rationalPoints,points,sourcePoints,M,y,FifthOwnRationalPopulation.dens]
  rw [FifthOwnRationalPopulation.pointTag pp.pos]
  apply rawNumeratorMono
  intro a ha
  exact mem_biUnion.mpr ⟨p,@MainRoutedOwnNative.tagMembership p s pp hp,ha⟩
theorem relativeResidual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀j p,Tagged N j p →
    let y := rationalCutoff N
    let M := fieldHeight N
    let V := sourceWidth k N j
    paidError y M V p/(reference y M V p)^2≤exp (-workScale N/12000) := by
  have growth := (tendsto_exp_mul_div_rpow_atTop 2 (1/12000) (by norm_num : (0:ℝ)<1/12000)).comp workTop
  filter_upwards [ownInputs late,referenceFloor late rh,primeMargins,mainRanges,
    growth.eventually_ge_atTop 32000,workTop.eventually_ge_atTop 1024]
      with N shapes refs price sizes growth Wbig
  intro j p hp y M V
  let X := divided k N j p
  let T := X*V
  let m := reference y M V p
  let W := workScale N
  obtain ⟨M32,V32,_,_,X1,TM,_,_,_,_,_,_,_,_,_⟩ := shapes j p hp
  have Tp : 0<T := Nat.mul_pos (by omega) ((by decide : 0<32).trans_le V32)
  have Wp : 0<W := by linarith only [Wbig]
  have mpos : 0<m := (exp_pos _).trans_le (refs j p hp)
  have Mu : log (M:ℝ)≤(5/4:ℝ)*W := sizes.2.2.2.2.2.1
  have Tl : (T.size:ℝ)≤6*W := by
    have sz := logSize Tp
    have h := log_le_log (Nat.cast_pos.mpr Tp) (show (T:ℝ)≤(M:ℝ)^2 by exact_mod_cast TM)
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [sz,h,Mu,Wbig]
  have poly : 4224*log (M:ℝ)*(T.size:ℝ)≤32000*W^2 := by
    have t := mul_le_mul Mu Tl (Nat.cast_nonneg _) (by positivity : 0≤(5/4:ℝ)*W)
    nlinarith only [t,sq_nonneg W]
  have eg : 32000*W^2≤exp (W/12000) := by
    change 32000≤exp ((1/12000:ℝ)*W)/W^(2:ℝ) at growth
    rw [rpow_two] at growth
    have o := (le_div_iff₀ (sq_pos_of_pos Wp)).mp growth
    simpa only [div_eq_mul_inv,one_mul,mul_comm W] using o
  have init := relativeErrorFromRH rh M32 mpos price.2.1 TM
  change _≤4224*log (M:ℝ)*(T.size:ℝ)/m at init
  refine init.trans ((div_le_div₀ (by positivity) (poly.trans eg) (exp_pos _) (refs j p hp)).trans_eq ?_)
  rw [←exp_sub]
  congr 1
  ring

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (width : ℝ) (wp : 0<width) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p : ℕ),Tagged N j p →
    let M:=fieldHeight N
    let V:=sourceWidth k N j
    let y:=rationalCutoff N
    let m:=reference y M V p
    let C:=fun Q r=>((rationalPoints k N j p Q r).card:ℝ)
    let t:=exp (-workScale N/12000)
    0<m ∧ (∀Q∈fieldPrimes M,1≤scale M Q ∧ scale M Q≤134/100) ∧
      originalMean M (fun Q r=>(C Q r/m-scale M Q)^2)≤t ∧
      originalMean M (fun Q r=>if width< |C Q r/m-scale M Q| then (1:ℝ) else 0)≤t/width^2 := by
  filter_upwards [NativeLateMainOwn.originalPopulation late rh,relativeResidual late rh,NativeLateMainOwn.ownInputs late,
    FifthIncomingPooledBudget.parentDenominatorLower rh,fieldAndWidthTop.1.eventually_ge_atTop 2000]
    with N pop relative sizes env m2000
  intro j p tag M V y m C t
  have mp : 0<m:=(pop j p tag).1
  have mpos : 0<(M:ℝ):=Nat.cast_pos.mpr ((by decide : 0<2000).trans_le m2000)
  have geom:=sizes j p tag
  have err:= (normalized (j:=1) (by decide) (by omega : 4≤M) tag.1 geom.2.2.2.1 env.2.2.1).1
  let F:=fun Q r=>C Q r/m-scale M Q
  have id (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) :
      (F Q r)^2=(1/m^2)*(wholeError y M V p Q r)^2:=by
    have pri:=(fieldPrimeData hQ).1
    have qpos : 0<(Q-1:ℕ):=by have :=pri.two_le;omega
    have qr : 0<((Q-1:ℕ):ℝ):=Nat.cast_pos.mpr qpos
    have qref : baseline Q (nums y M V p) (dens V)=m*scale M Q:=by
      rw [baseline,Nat.totient_prime pri]
      dsimp only [m,reference,scale]
      field_simp [mpos.ne',qr.ne']
    change (C Q r/m-scale M Q)^2=(1/m^2)*(C Q r-baseline Q (nums y M V p) (dens V))^2
    rw [qref];field_simp [mp.ne']
  have pay:=originalMono M (fun Q r=>(F Q r)^2) (fun Q r=>(1/m^2)*(wholeError y M V p Q r)^2)
    (fun Q hQ r _=>(id Q hQ r).le)
  rw [originalScale] at pay
  have e : originalMean M (fun Q r=>(F Q r)^2)≤t:=calc
    _ ≤ (1/m^2)*paidError y M V p:=pay.trans (mul_le_mul_of_nonneg_left err (by positivity))
    _ = paidError y M V p/m^2:=by ring
    _ ≤ _:=relative j p tag
  refine ⟨mp,fun Q hQ=>bounds m2000 hQ,e,?_⟩
  have prob:=originalMono M (fun Q r=>if width< |F Q r| then (1:ℝ) else 0)
    (fun Q r=>(1/width^2)*(F Q r)^2) (fun Q _ r _=>by
      by_cases h : width< |F Q r|
      · rw [if_pos h]
        have z:=pow_le_pow_left₀ wp.le h.le 2
        rw [sq_abs] at z
        calc (1:ℝ)=(1/width^2)*width^2:=by field_simp [wp.ne']
             _ ≤ _:=mul_le_mul_of_nonneg_left z (one_div_nonneg.mpr (sq_nonneg width))
      · rw [if_neg h];exact mul_nonneg (one_div_nonneg.mpr (sq_nonneg width)) (sq_nonneg _))
  rw [originalScale] at prob
  exact prob.trans ((mul_le_mul_of_nonneg_left e (one_div_nonneg.mpr (sq_nonneg width))).trans_eq (by ring))

end NativeLateMainFixedTag
