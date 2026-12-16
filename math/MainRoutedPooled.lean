module

public import FifthIncoming

@[expose] public section

/-! Astra 6.2. One pooled source-band rational residual on the original
rational environment and slope law. The fourth source lies below the
denominator interval, so the width and source band require separate guards. -/
noncomputable section
namespace MainRoutedPooled
open Finset Real FifthWindowCase FifthIncoming
open RationalSampling RationalGridEnergy SmoothDenominatorMarginal
open PhysicalRationalHistogram OriginalRational
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

/-- The integrated residual can include bands strictly below the denominator
interval. The support for the marked root still excludes the inadmissible slope. -/
theorem pooledResidual {q y M V P : ℕ} [Fact q.Prime] (mp : 0<M) (yp : y≤P)
    (qv : q≤V/2) (qP : q≤P) (vm : V≤3*M/4) (pm : 2*P≤3*M/4) :
    ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceResidualValue q y M V P Q t)^2)≤
      sourceResidualPrice q y M V P := by
  let A := pooledNumerators q y M V P
  let B := childDenominators V
  have qM : q≤3*M/4 := qP.trans (by omega)
  have vcap (Q : ℕ) (hQ : Q∈fieldPrimes M) (v : ℕ) (hv : v∈A) :
      0<v ∧ M*V≤16*v ∧ 8*v≤M*V ∧ v.Coprime Q ∧ v.Coprime q :=
    pooledData yp qP (fieldPrimeData hQ).1 (pm.trans_lt (fieldPrimeData hQ).2.1) hv
  have copB (Q : ℕ) (hQ : Q∈fieldPrimes M) (b : ℕ) (hb : b∈B) :
      b.Coprime Q ∧ b.Coprime q := by
    have bprime := (denominatorData hb).1
    exact ⟨primeCoprime bprime (fieldPrimeData hQ).1
      ((denominatorLe hb).trans_lt (vm.trans_lt (fieldPrimeData hQ).2.1)),
      (primeCoprime Fact.out bprime (qv.trans_lt (denominatorData hb).2.1)).symm⟩
  have rawPos (v : ℕ) (hv : v∈A) : 0<v ∧ 8*v≤M*V := by
    obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    have hd := tagData (sourcePrimeData hp).1.pos hk
    exact ⟨Nat.mul_pos (sourcePrimeData hp).1.pos hd.1,hd.2.2.1⟩
  have size (v : ℕ) (hv : v∈A) (b : ℕ) (hb : b∈B) : v*b≤productEnd M V := by
    have h := (rawPos v hv).2
    have hi : v≤numeratorEnd M V := by unfold numeratorEnd; omega
    exact Nat.mul_le_mul hi (denominatorLe hb)
  let zeroBin : Finset Unit := {()}
  have h := sampled q M (3*M/4) (productEnd M V) mp (fieldPrimes M) (offsets M) A B
    zeroBin zeroBin (fun _ => ()) (fun _ => ()) (fun _ _ => mem_singleton_self ())
    (fun _ _ => mem_singleton_self ()) (fun _ hQ => (fieldPrimeData hQ).1)
    (fun _ hQ => ⟨(fieldPrimeData hQ).2.1.le,(fieldPrimeData hQ).2.2⟩)
    (fun _ hQ _ hr => offsetLt hQ hr) size (fun v hv => (rawPos v hv).1)
    (fun _ hb => (denominatorData hb).1) (fun Q hQ v hv => (vcap Q hQ v hv).2.2.2)
    copB (fun _ => 1) (fun _ => 1) (fun Q => fieldUnit q M Q qM) (fun _ hQ => fieldUnitVal qM hQ)
  have all : ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,sampleSum q Q A B (offsets M) 1 1)≤
      sourceResidualPrice q y M V P := by
    simpa only [zeroBin,sum_singleton,cell,Finset.filter_true,sourceResidualPrice,A,B] using h
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun Q hQ => ?_)) (Nat.cast_nonneg _)) all
  letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
  let f := sampleCost Q q A B 1 1
  have nz (t : ℕ×ZMod q) : 0≤f t := sum_nonneg (fun _ _ => by split <;> first | exact sq_nonneg _ | exact le_rfl)
  rw [sampleSum,dif_neg (fieldPrimeData hQ).1.ne_zero]
  refine (sum_le_sum (g:=f) (fun t ht => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (fun _ ht => (mem_filter.mp ht).1) (fun t _ _ => nz t))
  have geo (v : ℕ) (hv : v∈A) (b : ℕ) (hb : b∈B) : 1*v≤t.1*b := by
    have hr := (mem_product.mp (mem_filter.mp ht).1).1
    have rm : M≤2*t.1 := by have rt := (mem_Ioc.mp hr).1; omega
    have bv : V≤2*b := by have bt := (denominatorData hb).2.1; omega
    have prod := Nat.mul_le_mul rm bv
    have hi := (rawPos v hv).2
    nlinarith only [prod,hi,Nat.zero_le (t.1*b)]
  have sc := RationalPopulationResidual.signedCount q Q t.1 1 V t.2 A B 1 1 (phaseUnit q M Q t)
    (by decide) (primeCoprime Fact.out (fieldPrimeData hQ).1 (qM.trans_lt (fieldPrimeData hQ).2.1)).symm
    (fun _ hb => denominatorLe hb) geo (by simp) (by simp) (fun v hv => (vcap Q hQ v hv).2.2.2)
    (copB Q hQ) (phaseUnitCode hQ t ht)
  simpa only [sourceResidualValue,sourcePrincipalValueEq,sourceCount,sourcePoints,f,A,B] using sc.le

/-- The original unconditioned rational second moment for a complete band. -/
theorem pooledSecondMoment (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(q y M V P : ℕ) [Fact q.Prime], 4≤M → 0<envSize M → y≤P →
      q≤V/2 → q≤P → V≤3*M/4 → 2*P≤3*M/4 →
      (∀Q∈fieldPrimes M,sourceAllowance C q M V P Q≤sourceReference q y M V P) →
      sourceSquareMean q y M V P≤50*(sourceReference q y M V P)^2+
        2*sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q) := by
  obtain ⟨C,cz,principal⟩ := sourcePrincipal grh
  refine ⟨C,cz,?_⟩
  intro q y M V P qq m4 ep yp qv qP vm pm allowance
  let m := sourceReference q y M V P
  let K := ((3*M/4:ℕ):ℝ)
  let den := envSize M*(q:ℝ)
  have kp : 0<K := Nat.cast_pos.mpr (by show 0<3*M/4; omega)
  have dp : 0<den := mul_pos ep (Nat.cast_pos.mpr qq.out.pos)
  have ct (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) :
      (sourceCount q y M V P Q t.1 t.2:ℝ)^2≤50*m^2+2*(sourceResidualValue q y M V P Q t)^2 := by
    letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
    let H := sourceResidualValue q y M V P Q t
    have main := sourceReferenceCap (q:=q) (y:=y) (V:=V) (P:=P) m4 hQ
    have pp := principal Q q y M V P yp qP qv (phaseUnit q M Q t)
    rw [←sourcePrincipalValueEq] at pp
    have cap := (abs_le.mp pp).2
    have raw : (sourceCount q y M V P Q t.1 t.2:ℝ)≤5*m+|H| := by
      have hh := le_abs_self (sourceResidualValue q y M V P Q t)
      dsimp only [sourceResidualValue] at hh
      dsimp only [H,sourceResidualValue,m]
      linarith only [hh,main,cap,allowance Q hQ]
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) raw 2
    nlinarith only [sq,sq_abs H,sq_nonneg (5*m-|H|)]
  let E := ∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceResidualValue q y M V P Q t)^2
  have energy : K*E≤sourceResidualPrice q y M V P := pooledResidual (by omega) yp qv qP vm pm
  have all : (∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceCount q y M V P Q t.1 t.2:ℝ)^2)≤
      50*m^2*den+2*E := by
    refine (sum_le_sum (fun Q hQ => sum_le_sum (fun t _ => ct Q hQ t))).trans ?_
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul,E]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right numberAdmissible
      (by positivity : 0≤(50:ℝ)*m^2)) _).trans_eq (by dsimp [den]; ring)
  calc
    _ ≤ (50*m^2*den+2*E)/den := div_le_div_of_nonneg_right all dp.le
    _ = 50*m^2+2*(K*E)/(K*den) := by field_simp [dp.ne',kp.ne'] <;> ring
    _ ≤ _ := by
      apply add_le_add_right
      have hz := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left energy (by norm_num : (0:ℝ)≤2))
        (mul_nonneg kp.le dp.le)
      simpa only [K,den,mul_assoc] using hz

#print axioms MainRoutedPooled.pooledResidual
#print axioms MainRoutedPooled.pooledSecondMoment
end MainRoutedPooled
