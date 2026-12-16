module

public import MainRoutedEarlyNormalization

@[expose] public section

/-! Astra 6.2. Unrestricted first and second moments and rational
excess of each complete main-source band on the prospective root law. -/
noncomputable section
namespace MainRoutedEarlyPopulation

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming incomingData)
open FifthChildRationalGrid (markedMean markedMeanSum markedMono markedAdd markedScale markedConst)
open scoped Classical Topology BigOperators

set_option maxRecDepth 11000
set_option maxHeartbeats 5700000

def excess (q y M V P Q r : ℕ) (s : ZMod q) : ℝ :=
  max ((sourceCount q y M V P Q r s:ℝ)-5*sourceReference q y M V P) 0

theorem rationalMomentsAll (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming N,
      q.val≤childCeiling N j →
      let V := sourceWidth N j
      let P := lowEdge s
      let J := mesh N
      letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
      let m := sourceReference q.val (y N) (M N) V P
      markedMean q.val (M N) (fun Q r t => (sourceCount q.val (y N) (M N) V P Q r t:ℝ))≤27*m ∧
      markedMean q.val (M N) (fun Q r t => (sourceCount q.val (y N) (M N) V P Q r t:ℝ)^2)≤52*m^2 ∧
      markedMean q.val (M N) (fun Q r t => (excess q.val (y N) (M N) V P Q r t)^2)≤m^2/(J:ℝ)^2 := by
  obtain ⟨C,C0,principal⟩ := sourcePrincipal grh
  filter_upwards [MainRoutedPoolPrices.allowanceAll rh C0,MainRoutedPoolPrices.paidGrid rh grh,
    actualGuards,MainRoutedPoolPrices.poolFloor rh grh,meshRanges,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N allow paid geom floor meshes plenty
  intro j s band q qY V P J m
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  have g := geom j s band
  let Cnt (Q r : ℕ) (t : ZMod q.val) : ℝ := sourceCount q.val (y N) (M N) V P Q r t
  let Err (Q r : ℕ) (t : ZMod q.val) : ℝ := sourceResidualValue q.val (y N) (M N) V P Q (r,t)
  have env := plenty.2.2.1
  have Mp : 0<M N := (by decide : 0<32).trans_le g.fieldLarge
  have m0 : 0<m := (exp_pos _).trans_le (floor j s band q qY)
  have jp : 1≤(J:ℝ) := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshes.1)
  have qp := (incomingData q).1.pos
  have qv := qY.trans g.childUnderWidth
  have qP := (qY.trans_lt g.childAboveTag).le
  have allowQ := allow j s band q
  have paidHere : MainRoutedPooledCells.paidError q.val (y N) (M N) V P≤m^2/(J:ℝ)^2 :=
    paid j s band q qY
  have ratio := MainRoutedPooled.pooledResidual Mp g.tagAboveSmooth qv qP g.widthPrime g.upperTag
  have factor0 : 0<((3*M N/4:ℕ):ℝ) := Nat.cast_pos.mpr (by have _h := g.fieldLarge; omega)
  have d0 : 0<envSize (M N)*(q.val:ℝ) := mul_pos env (Nat.cast_pos.mpr qp)
  have residual : markedMean q.val (M N) (fun Q r t => (Err Q r t)^2)≤
      MainRoutedPooledCells.paidError q.val (y N) (M N) V P := by
    rw [markedMeanSum]
    unfold MainRoutedPooledCells.paidError
    convert div_le_div_of_nonneg_right ratio (mul_nonneg factor0.le d0.le) using 1
    · dsimp only [Err]
      field_simp [factor0.ne',d0.ne',(Nat.cast_ne_zero.mpr qp.ne' : (q.val:ℝ)≠0),env.ne']
      ring
    · ring
  have major (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (t : ZMod q.val) :
      Cnt Q r t≤5*m+|Err Q r t| := by
    letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
    have base := sourceReferenceCap (q:=q.val) (y:=y N) (V:=V) (P:=P)
      ((by decide : 4≤32).trans g.fieldLarge) hQ
    have minor := principal Q q.val (y N) (M N) V P g.tagAboveSmooth qP qv
      (phaseUnit q.val (M N) Q (r,t))
    rw [←sourcePrincipalValueEq] at minor
    have a := (abs_le.mp minor).2
    have b := (allowQ Q hQ).trans (div_le_self m0.le (one_le_pow₀ (n := 2) jp))
    have c := le_abs_self (Err Q r t)
    change Cnt Q r t-sourcePrincipalValue q.val (y N) (M N) V P Q (r,t)≤|Err Q r t| at c
    linarith only [base,a,b,c]
  have sq := markedMono q.val (M N) (fun Q r t => (Cnt Q r t)^2)
    (fun Q r t => 50*m^2+2*(Err Q r t)^2) (fun Q hQ r _ t _ => by
      have o := pow_le_pow_left₀ (Nat.cast_nonneg (sourceCount q.val (y N) (M N) V P Q r t))
        (major Q hQ r t) 2
      change (Cnt Q r t)^2≤50*m^2+2*(Err Q r t)^2
      nlinarith only [o,sq_abs (Err Q r t),sq_nonneg (5*m-|Err Q r t|)])
  rw [markedAdd,markedScale,markedScale] at sq
  have s2 : markedMean q.val (M N) (fun Q r t => (Cnt Q r t)^2)≤52*m^2 := by
    have principal := mul_le_mul_of_nonneg_left (markedConst q.val (M N) env (sq_nonneg m))
      (by norm_num : (0:ℝ)≤50)
    have h := (residual.trans paidHere).trans
      (div_le_self (sq_nonneg m) (one_le_pow₀ (n := 2) jp))
    linarith only [sq,principal,h]
  have s1 : markedMean q.val (M N) Cnt≤27*m := by
    have pay := markedMono q.val (M N) Cnt
      (fun Q r t => (1/(2*m))*(Cnt Q r t)^2+m/2)
      (fun Q _ r _ t _ => by
        change Cnt Q r t≤(1/(2*m))*(Cnt Q r t)^2+m/2
        rw [show (1/(2*m))*(Cnt Q r t)^2+m/2=((Cnt Q r t)^2+m^2)/(2*m) by
          field_simp [m0.ne'] <;> ring]
        exact (le_div_iff₀ (mul_pos (by norm_num) m0)).mpr
          (by nlinarith only [sq_nonneg (Cnt Q r t-m)]))
    rw [markedAdd,markedScale] at pay
    have v := mul_le_mul_of_nonneg_left s2 (by positivity : 0≤1/(2*m))
    have c := markedConst q.val (M N) env (half_pos m0).le
    rw [show (1/(2*m))*(52*m^2)=26*m by field_simp [m0.ne'] <;> ring] at v
    linarith only [pay,v,c,m0]
  refine ⟨s1,s2,?_⟩
  apply (markedMono q.val (M N) _ (fun Q r t => (Err Q r t)^2) ?_).trans (residual.trans paidHere)
  intro Q hQ r _ t _
  have a := major Q hQ r t
  change (max (Cnt Q r t-5*m) 0)^2≤(Err Q r t)^2
  rw [←sq_abs (Err Q r t)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [a]) (abs_nonneg _)) 2

theorem rationalMoments (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),j.val<3 → Bands N j s → ∀q : Incoming N,
      q.val≤childCeiling N j →
      let V := sourceWidth N j
      let P := lowEdge s
      let J := mesh N
      letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
      let m := sourceReference q.val (y N) (M N) V P
      markedMean q.val (M N) (fun Q r t => (sourceCount q.val (y N) (M N) V P Q r t:ℝ))≤27*m ∧
      markedMean q.val (M N) (fun Q r t => (sourceCount q.val (y N) (M N) V P Q r t:ℝ)^2)≤52*m^2 ∧
      markedMean q.val (M N) (fun Q r t => (excess q.val (y N) (M N) V P Q r t)^2)≤m^2/(J:ℝ)^2 := by
  filter_upwards [rationalMomentsAll rh grh] with N all
  exact fun j s _ band=>all j s band

theorem meanFloor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),j.val<3 → Bands N j s → ∀q : Incoming N,
      q.val≤childCeiling N j →
      exp ((2/1000:ℝ)*H N)≤
        sourceReference q.val (y N) (M N) (sourceWidth N j) (lowEdge s)*
          MainRoutedEarlyNormalization.density N j q.val := by
  filter_upwards [MainRoutedPoolPrices.poolFloor rh grh,MainRoutedEarlyNormalization.densityRatio rh,
    scaleTop.eventually_ge_atTop 400,timeTop.eventually_ge_atTop 0] with N floor density root H0
  intro j s early band q qY
  have d := (density j s q.val early band (incomingData q).1.pos qY).2.1
  have price := mul_le_mul (floor j s band q qY) d (exp_pos _).le
    ((exp_pos _).le.trans (floor j s band q qY))
  rw [←exp_add] at price
  apply le_trans (exp_le_exp.mpr ?_) price
  change (2/1000:ℝ)*H N≤rootScale N*H N/400+ -(966/1000:ℝ)*H N
  linarith only [mul_le_mul_of_nonneg_right root H0,H0]

#print axioms MainRoutedEarlyPopulation.rationalMoments
#print axioms MainRoutedEarlyPopulation.meanFloor
end MainRoutedEarlyPopulation
