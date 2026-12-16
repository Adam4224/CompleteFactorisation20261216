module

public import MainRoutedSchedule
public import MainRoutedPooled

@[expose] public section

/-! Astra 6.2. Rational estimates on the actual complete source bands
in all five windows of the original integer schedule. -/
noncomputable section
namespace MainRoutedRational
open Finset Filter Real IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule
open FifthHighBoxes (E)
open FifthOwnRationalPopulation (rationalCutoff fieldHeight workScale workTop scaleTop mesh mainRanges
  envLower primePrice primeMargins)
open scoped Classical BigOperators Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

def lowEdge (s : ℕ) : ℕ := 2^(s-1)

structure Gates (N : ℕ) (j : Fin 5) (s : ℕ) : Prop where
  fieldLarge : 32≤fieldHeight N
  fieldLog : workScale N≤log (fieldHeight N:ℝ)
  widthLarge : 32≤sourceWidth N j
  widthCap : sourceWidth N j^2≤fieldHeight N
  widthPrime : sourceWidth N j≤3*fieldHeight N/4
  upperTag : 2*lowEdge s≤3*fieldHeight N/4
  tagAboveSmooth : rationalCutoff N≤lowEdge s
  childAboveTag : childCeiling N j<lowEdge s
  childUnderWidth : childCeiling N j≤sourceWidth N j/2

theorem actualGuards : ∀ᶠ N : ℕ in atTop,∀j s,Bands N j s → Gates N j s := by
  filter_upwards [actualBands,windowBounds,mainRanges,MainInternalPhysicalScale.bounds,
    workTop.eventually_ge_atTop 10000,scaleTop.eventually_ge_atTop 1000000000,FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0]
    with N bands win main phys Wbig xBig Hpos
  intro j s hs
  let V := sourceWidth N j
  let M := fieldHeight N
  let P := lowEdge s
  let W := workScale N
  have Wp : 0<W := by linarith only [Wbig]
  have WH : 1000000000*H N≤W := mul_le_mul_of_nonneg_right xBig Hpos.le
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have pp : 0<(P:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ml : W≤log (M:ℝ) := main.2.2.2.2.1
  have mp : 0<(M:ℝ) := by
    by_contra! hp
    have z := le_antisymm hp (Nat.cast_nonneg M)
    rw [z,log_zero] at ml
    exact (not_le.mpr Wp) ml
  have v := bands j s hs
  have vl : (3/500:ℝ)*W≤log (V:ℝ) := by
    have z := v.widthLarge
    have w : (3/5:ℝ)*W≤E (topBits N) := main.1
    linarith only [z,w]
  have vu : log (V:ℝ)≤(350/1000:ℝ)*W := by
    have z := v.widthSmall
    have w : E (topBits N)≤(698/1000:ℝ)*W := phys.top
    linarith only [z,w,Wp]
  have pl : (1/100:ℝ)*W≤log (P:ℝ) := by
    have x := mul_le_mul_of_nonneg_right (xfracRange j).1
      (show (0:ℝ)≤topBits N by exact Nat.cast_nonneg _)
    have l := (win j s hs).1
    have z : (1/40:ℝ)*(topBits N:ℝ)≤((s-1:ℕ):ℝ) := by
      linarith only [x,l,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)]
    have pay := mul_le_mul_of_nonneg_right z (log_pos (by norm_num : (1:ℝ)<2)).le
    have logP : log (P:ℝ)=((s-1:ℕ):ℝ)*log 2 := by simp [P,lowEdge,log_pow]
    rw [logP]
    have w : (3/5:ℝ)*W≤E (topBits N) := main.1
    linarith only [pay,w,Wp,show (1/40:ℝ)*(topBits N:ℝ)*log 2=E (topBits N)/40 by unfold E;ring]
  have pu : log (P:ℝ)≤(7/10:ℝ)*W := by
    have rz := (win j s hs).2
    have x := mul_le_mul_of_nonneg_right (xfracRange j).2
      (show (0:ℝ)≤topBits N by exact Nat.cast_nonneg _)
    have a : ((s-1:ℕ):ℝ)≤s := Nat.cast_le.mpr (Nat.sub_le _ _)
    have z : ((s-1:ℕ):ℝ)≤topBits N := by
      linarith only [rz,x,a,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)]
    have pay := mul_le_mul_of_nonneg_right z (log_pos (by norm_num : (1:ℝ)<2)).le
    have logP : log (P:ℝ)=((s-1:ℕ):ℝ)*log 2 := by simp [P,lowEdge,log_pow]
    rw [logP]
    have w : E (topBits N)≤(698/1000:ℝ)*W := phys.top
    exact pay.trans (le_trans w (by linarith only [Wp]))
  have m32 : 32≤M := by
    have b32 : log (32:ℝ)≤31 := by
      simpa only [show (32:ℝ)-1=31 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    exact_mod_cast (log_le_log_iff (by norm_num : (0:ℝ)<32) mp).mp (by linarith only [b32,ml,Wbig])
  have v32 : 32≤V := by
    have b32 : log (32:ℝ)≤31 := by
      simpa only [show (32:ℝ)-1=31 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    exact_mod_cast (log_le_log_iff (by norm_num : (0:ℝ)<32) vp).mp (by linarith only [b32,vl,Wbig])
  have vCap : V^2≤M := by
    have logCap : log ((V:ℝ)^2)≤log (M:ℝ) := by rw [log_pow];norm_num;linarith only [vu,ml,Wp]
    exact_mod_cast (log_le_log_iff (sq_pos_of_pos vp) mp).mp logCap
  have vPrime : V≤3*M/4 := by
    have two : 2*V≤V^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right V (by omega)
    omega
  have pCap : 4*P≤M := by
    have quad : 0<(4:ℝ)*(P:ℝ) := mul_pos (by norm_num) pp
    have l : log ((4:ℝ)*(P:ℝ))≤log (M:ℝ) := by
      rw [log_mul (by norm_num) pp.ne']
      linarith only [pu,ml,Wbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    exact_mod_cast (log_le_log_iff quad mp).mp l
  have yP : rationalCutoff N≤P := by
    have yp : 0<(rationalCutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have yl : log (rationalCutoff N:ℝ)≤1100*H N := main.2.2.2.2.2.2.2
    exact_mod_cast (log_le_log_iff yp pp).mp (by linarith only [yl,pl,WH,Hpos])
  exact ⟨m32,ml,v32,vCap,vPrime,by omega,yP,v.routeLow,v.rootFits⟩


theorem finiteResidual (rh : RiemannHypothesis) {q y M V P : ℕ}
    (q0 : 0<q) (m32 : 32≤M) (mPrice : primePrice M≤(M:ℝ)/32)
    (volume : V^2≤M) :
    sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q)≤
      (4224*log (M:ℝ)*(productEnd M V).size)*sourceReference q y M V P := by
  let Ql := ((3*M/4:ℕ):ℝ)
  let X := (M:ℝ)
  let T := productEnd M V
  let A : ℝ := (pooledNumerators q y M V P).card
  let B : ℝ := (childDenominators V).card
  let m := sourceReference q y M V P
  have X1 : 1<X := by dsimp only [X];exact_mod_cast ((by decide : 1<32).trans_le m32)
  have xp := zero_lt_one.trans X1
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr q0
  have lp := log_pos X1
  have e := envLower rh m32 mPrice
  have ql : X/2≤Ql := by
    have r : (M:ℝ)≤2*((3*M/4:ℕ):ℝ) := by exact_mod_cast (show M≤2*(3*M/4) by omega)
    linarith only [r]
  have room : T≤M^2 := by
    dsimp only [T,productEnd,numeratorEnd]
    calc
      _ ≤ M*V*V := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      _ = M*(V^2) := by ring
      _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_left M volume
  have t : (T:ℝ)≤X^2 := by dsimp only [X]; exact_mod_cast room
  have t0 : 0≤(T:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
  have pad : X^2+4*Real.pi*((T:ℝ)+1)≤33*X^2 := by
    have p := mul_le_mul_of_nonneg_right pi_le_four t0
    have x := one_le_pow₀ (n := 2) X1.le
    nlinarith only [p,x,t]
  have product : A*B=m*((q:ℝ)*X) := by
    change A*B=(A*B/((q:ℝ)*X))*((q:ℝ)*X)
    rw [div_mul_cancel₀ _ (mul_pos qp xp).ne']
  have scalar : 0≤(T.size:ℝ)*(A*B) := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have bound := mul_le_mul_of_nonneg_right pad scalar
  have denLo : (X/2)*(X^2/(64*log X))*(q:ℝ)≤Ql*envSize M*(q:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul ql e (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) lp.le))
      ((div_pos xp (by norm_num)).trans_le ql).le) qp.le
  have day : 0<(X/2)*(X^2/(64*log X))*(q:ℝ) :=
    mul_pos (mul_pos (div_pos xp (by norm_num)) (div_pos (sq_pos_of_pos xp) (mul_pos (by norm_num) lp))) qp
  have priceLo : 0≤33*X^2*((T.size:ℝ)*(A*B)) := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) scalar
  unfold sourceResidualPrice
  have rearrange : (T.size:ℝ)*A*B=(T.size:ℝ)*(A*B) := by ring
  change (X^2+4*Real.pi*((T:ℝ)+1))*((T.size:ℝ)*A*B)/(Ql*envSize M*q)≤_
  rw [rearrange]
  apply (div_le_div₀ priceLo bound day denLo).trans_eq
  rw [product]
  change 33*X^2*((T.size:ℝ)*(m*((q:ℝ)*X)))/((X/2)*(X^2/(64*log X))*(q:ℝ))=
    (4224*log X*(T.size:ℝ))*m
  field_simp [qp.ne',xp.ne',lp.ne']
  ring

/-- The original rational square energy per draw of (Q,r,s). -/
def residualMean (q y M V P : ℕ) [Fact q.Prime] : ℝ :=
  (∑ Q∈fieldPrimes M, ∑ t∈allowedLabels q M Q,
    (sourceResidualValue q y M V P Q t)^2)/(envSize M*q)

theorem originalResidual (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (j : Fin 5) (s q : ℕ) [Fact q.Prime], Bands N j s → q≤childCeiling N j →
    let M := fieldHeight N
    let y := rationalCutoff N
    let V := sourceWidth N j
    let P := lowEdge s
    residualMean q y M V P ≤
      (4224*log (M:ℝ)*(productEnd M V).size)*sourceReference q y M V P := by
  filter_upwards [actualGuards, primeMargins] with N guards ⟨_,price,_⟩
  intro j s q qFact hs hq M y V P
  have g := guards j s hs
  have qp : 0<q := qFact.out.pos
  have m32 : 32≤M := g.fieldLarge
  have mp : 0<M := (by decide : 0<32).trans_le m32
  have ml : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
  have ep : 0<envSize M :=
    (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr mp)) (mul_pos (by norm_num) ml)).trans_le
      (envLower rh g.fieldLarge price)
  have kp : (0:ℝ)<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  let A := ∑ Q∈fieldPrimes M, ∑ t∈allowedLabels q M Q, (sourceResidualValue q y M V P Q t)^2
  have energy := MainRoutedPooled.pooledResidual mp g.tagAboveSmooth
    (hq.trans g.childUnderWidth) ((hq.trans_lt g.childAboveTag).le) g.widthPrime g.upperTag
  change (((3*M/4:ℕ):ℝ)*A)≤sourceResidualPrice q y M V P at energy
  calc
    residualMean q y M V P =
        (((3*M/4:ℕ):ℝ)*A)/(((3*M/4:ℕ):ℝ)*envSize M*q) := by
      unfold residualMean
      change A/(envSize M*q)=_
      field_simp [kp.ne',ep.ne',(Nat.cast_ne_zero.mpr qp.ne' : (q:ℝ)≠0)]
    _ ≤ sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q) :=
      div_le_div_of_nonneg_right energy (mul_nonneg (mul_nonneg kp.le ep.le) (Nat.cast_nonneg _))
    _ ≤ _ := finiteResidual rh qp g.fieldLarge price g.widthCap

#print axioms MainRoutedRational.actualGuards
#print axioms MainRoutedRational.originalResidual


end MainRoutedRational
