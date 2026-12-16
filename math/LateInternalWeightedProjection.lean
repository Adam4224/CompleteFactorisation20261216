module

public import PrintedMainWeightScale
public import LateInternalProjectionRates
public import MainInternalMarked
public import NativeMainIncomingWeights
public import LateAuxiliaryWeightedProjection

@[expose] public section

/-! Astra 6.2. Pay the weighted rational projection at the exact
deterministic centre on all internal levels of the late fixed schedule. -/
noncomputable section
namespace LateInternalWeightedProjection

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational FifthChildRationalPopulation
open FifthOwnRationalPopulation (scaleTop timeTop workTop workScale mainRanges)
open NativeWeightedPooledCentre NativeWeightedRationalPoints PrintedMainWeightedEnergy
open PrintedMainWeightScale (scaleLower)
open NativeLateMainSchedule LateInternalGeometry
open LateInternalProjectionPrices (prefixRatio sizes residual)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem paid {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,lower k N≤e → e≤upper k N → (pr : q.Prime) →
      2^lower k N≤q → q≤2^e → ∀w : ℕ→ℝ,
      let V:=width k N e
      let U:=childNumerators q (y N) (M N) V
      let B:=childDenominatorsAt q V
      let a:=scale q (M N) U B w
      (∀b∈B,ω≤w b ∧ |w b|≤1) →
      letI : Fact q.Prime := ⟨pr⟩
      0<a ∧ FifthChildRationalGrid.markedMean q (M N)
        (fun Q r s=>(weighted (childBox q (y N) (M N) V Q r s) w/a-primeBias (M N) Q)^2)≤
        exp (-(24/25:ℝ)*H N)/(8*ω^2)+8*(exp (-workScale N/100))^2 := by
  obtain ⟨C,c0,sieve⟩:=PrintedMainWeightedEnergy.weightedRaw grh
  filter_upwards [prefixRatio late rh c0,residual late rh,sizes late,
    LateInternalRational.referenceFloor late rh,FifthIncomingPooledBudget.parentDenominatorLower rh]
    with N allowance residue guard floor many
  intro e q elo ehi pr qlo qhi w V U B a bw
  letI : Fact q.Prime := ⟨pr⟩
  let m:=childReference q (y N) (M N) V
  let d:ℝ:=((3*M N/4:ℕ):ℝ)*envSize (M N)*(q:ℝ)
  let δ:=exp (-workScale N/100)
  let E:=fun Q : ℕ=>(∑b∈B,|w b|)*prefixError C q (M N) V/Q.totient
  have mp : 0<m := (exp_pos _).trans_le (floor e q elo ehi pr qlo qhi)
  have M0 : 0<M N := (by decide : 0<32).trans_le many.1
  have MR : 0<(M N:ℝ) := Nat.cast_pos.mpr M0
  have dp : 0<d := mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) many.2.2.1) (Nat.cast_pos.mpr pr.pos)
  have al : ω*m≤a := scaleLower pr.pos M0 ω0.le w (fun _ hb=>(bw _ hb).1)
  have ap : 0<a := (mul_pos ω0 mp).trans_le al
  have E0 : 0≤prefixError C q (M N) V :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg c0 (rpow_nonneg (Nat.cast_nonneg _) _)))
      (rpow_nonneg (Nat.cast_nonneg _) _)
  have site (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) : (E Q)^2≤(2*δ*a)^2 := by
    have sumEq : (∑b∈B,|w b|)=(∑b∈B,w b) :=
      sum_congr rfl (fun b hb=>abs_of_nonneg (ω0.le.trans (bw b hb).1))
    have tp : 0<(Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos)
    have qt : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr pr.pos)
    have b0 : 0≤∑b∈B,w b := sum_nonneg (fun b hb=>ω0.le.trans (bw b hb).1)
    have bQ : 0≤primeBias (M N) Q ∧ primeBias (M N) Q≤2 := LateAuxiliaryWeightedProjection.biasCap many.1 hQ
    have exact : prefixError C q (M N) V≤δ*((U.card:ℝ)/q.totient) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ qt).mpr
      have z := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le q)) E0).trans
        (by simpa only [mul_comm (prefixError C q (M N) V)] using allowance e q elo ehi pr qlo qhi)
      exact z
    have EN : 0≤E Q := by dsimp only [E];rw [sumEq];exact div_nonneg (mul_nonneg b0 E0) tp.le
    have eb : E Q≤δ*a*primeBias (M N) Q := by
      dsimp only [E]
      rw [sumEq]
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left exact b0) tp.le).trans_eq
      dsimp only [a,scale,primeBias]
      field_simp [MR.ne',qt.ne',tp.ne'] <;> ring
    exact pow_le_pow_left₀ EN (eb.trans ((mul_le_mul_of_nonneg_left bQ.2
      (mul_nonneg (exp_pos _).le ap.le)).trans_eq (by ring))) 2
  have epay := (FifthChildRationalGrid.markedMono q (M N) (fun Q _ _=>(E Q)^2)
      (fun _ _ _=>(2*δ*a)^2) (fun Q hQ _ _ _ _=>site Q hQ)).trans
    (FifthChildRationalGrid.markedConst q (M N) many.2.2.1 (sq_nonneg _))
  have lS : largeSievePrice (M N) V U B w≤residualPrice q (y N) (M N) V := by
    have sw : (∑b∈B,(w b)^2)≤(B.card:ℝ) := by
      calc
        _ ≤ ∑_b∈B,(1:ℝ) := sum_le_sum (fun b hb=>by
          simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bw b hb).2 2)
        _ = _ := by simp
    unfold largeSievePrice residualPrice
    push_cast
    dsimp only [U,B]
    have fac0 : 0≤((M N:ℝ)^2+4*Real.pi*(productEnd (M N) V+1)) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) pi_pos.le)
        (add_nonneg (Nat.cast_nonneg _) (by norm_num)))
    apply mul_le_mul_of_nonneg_left _ fac0
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sw (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have ⟨_,_,_,ym,vm,qm,_⟩:=guard e q elo ehi pr.pos qhi
  have raw:=sieve q (y N) (M N) V ((by decide : 4≤32).trans many.1) many.2.2.1 ym vm qm w
  have priced : 2*largeSievePrice (M N) V U B w/d≤
      (exp (-(24/25:ℝ)*H N)/8)*m^2 := by
    have b := residue e q elo ehi pr qlo qhi
    change residualPrice q (y N) (M N) V/(d*(m/4)^2)≤_ at b
    have bb := (div_le_iff₀ (mul_pos dp (sq_pos_of_pos (div_pos mp (by norm_num))))).mp b
    apply (div_le_iff₀ dp).mpr
    have eq : (exp (-(24/25:ℝ)*H N)/8*m^2)*d=2*(exp (-(24/25:ℝ)*H N)*(d*(m/4)^2)) := by ring
    rw [eq]
    linarith only [bb,lS]
  let G:=fun Q r (s : ZMod q)=>(weighted (childBox q (y N) (M N) V Q r s) w-a*primeBias (M N) Q)^2
  have GC : FifthChildRationalGrid.markedMean q (M N) G≤
      (exp (-(24/25:ℝ)*H N)/8)*m^2+2*(2*δ*a)^2 :=
    raw.trans (add_le_add (by simpa only [d,mul_assoc] using priced)
      (mul_le_mul_of_nonneg_left epay (by norm_num)))
  have eq (Q r : ℕ) (s : ZMod q) :
      (weighted (childBox q (y N) (M N) V Q r s) w/a-primeBias (M N) Q)^2=(1/a^2)*G Q r s := by
    dsimp only [G]
    field_simp [ap.ne']
  refine ⟨ap,?_⟩
  simp_rw [eq]
  rw [FifthChildRationalGrid.markedScale]
  have coeff : (exp (-(24/25:ℝ)*H N)/8)*m^2≤(exp (-(24/25:ℝ)*H N)/(8*ω^2))*a^2 := by
    have l := pow_le_pow_left₀ (mul_nonneg ω0.le mp.le) al 2
    calc
      _ = (exp (-(24/25:ℝ)*H N)/(8*ω^2))*(ω*m)^2 := by field_simp [ω0.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left l (div_nonneg (exp_pos _).le (mul_nonneg (by norm_num) (sq_nonneg _)))
  have f0 : 0≤1/a^2 := div_nonneg zero_le_one (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left GC f0).trans
  have z := add_le_add coeff (le_refl (2*(2*δ*a)^2))
  have sold := mul_le_mul_of_nonneg_left z f0
  apply sold.trans
  apply le_of_eq
  dsimp only [δ]
  field_simp [ap.ne',ω0.ne']
  ring
end LateInternalWeightedProjection
#print axioms LateInternalWeightedProjection.paid
