module

public import NativeWeightedRoutedAllowance
public import OriginalWeightedExcess

@[expose] public section

/-! Astra 6.2. Weighted projection and tail on every actual routed
complete incoming octave in the printed integer main schedule. -/
noncomputable section
namespace NativeWeightedRoutedTail
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule MainRoutedRational MainRoutedPoolPrices
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming incomingData)
open FifthOwnRationalPopulation (mesh meshRanges primeMargins envLower)
open FifthChildRationalGrid (markedMean markedMeanSum markedConst markedMono markedScale)
open NativeWeightedRationalPoints NativeWeightedPooledCentre
open scoped Classical Topology BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000

abbrev numerator (q y M V P : ℕ) := pooledNumerators q y M V P
abbrev denominator (V : ℕ) := childDenominators V

def center (q y M V P : ℕ) (w : ℕ→ℝ) := scale q M (numerator q y M V P) (denominator V) w

def discrepancy (q y M V P : ℕ) (w : ℕ→ℝ) (Q r : ℕ) (s : ZMod q) : ℝ :=
  weighted (sourcePoints q y M V P Q r s) w-center q y M V P w*primeBias M Q

private theorem scaleLower (q y M V P : ℕ) (w : ℕ→ℝ) (ω : ℝ) (ω0 : 0≤ω)
    (qp : 0<q) (mp : 0<M) (low : ∀b∈denominator V,ω≤w b) :
    ω*sourceReference q y M V P≤center q y M V P w := by
  let A : ℝ := (numerator q y M V P).card
  let B : ℝ := (denominator V).card
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have p0 : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp)
  have m0 : 0<(M:ℝ) := Nat.cast_pos.mpr mp
  have weight : B*ω≤∑b∈denominator V,w b := by
    have h := sum_le_sum (fun b h=>low b h)
    simpa only [sum_const,nsmul_eq_mul] using h
  have price : A/(q:ℝ)≤A/q.totient := div_le_div_of_nonneg_left (Nat.cast_nonneg _) p0
    (Nat.cast_le.mpr (Nat.totient_le q))
  have prod := mul_le_mul weight price (div_nonneg (Nat.cast_nonneg _) q0.le) ((mul_nonneg (Nat.cast_nonneg _) ω0).trans weight)
  apply (div_le_div_of_nonneg_right prod m0.le).trans'
  change ω*(A*B/((q:ℝ)*M))≤(B*ω*(A/q))/M
  exact (by field_simp [q0.ne',m0.ne'] : ω*(A*B/((q:ℝ)*M))=(B*ω*(A/q))/M).le

theorem energy (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming N,q.val≤childCeiling N j →
    let V := sourceWidth N j
    let P := lowEdge s
    let m := sourceReference q.val (y N) (M N) V P
    ∀w : ℕ→ℝ,(∀b∈denominator V,|w b|≤1) →
      (by letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
          exact markedMean q.val (M N) (fun Q r t=>(discrepancy q.val (y N) (M N) V P w Q r t)^2)≤
            4*m^2/(mesh N:ℝ)^2) := by
  obtain ⟨C,C0,raw⟩ := NativeWeightedPooledCentre.weightedRaw grh
  filter_upwards [NativeWeightedRoutedAllowance.routed rh C0,paidGrid rh grh,actualGuards,primeMargins,
    meshRanges] with N allow sieve guards price meshInfo
  intro j s band q hq V P m w weight
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let U := numerator q.val (y N) (M N) V P
  let B := denominator V
  let δ := (∑b∈B,|w b|)
  let J := (mesh N:ℝ)
  have g := guards j s band
  have m32 := g.fieldLarge
  have hp : 0<M N := (by decide : 0<32).trans_le m32
  have hlog : 0<log (M N:ℝ) := log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le m32))
  have env : 0<envSize (M N) := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr hp))
    (mul_pos (by norm_num) hlog)).trans_le (envLower rh m32 price.2.1)
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr (incomingData q).1.pos
  have J1 : (1:ℝ)≤J := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshInfo.1)
  have Jp : 0<J := zero_lt_one.trans_le J1
  have js : 1≤J^2 := one_le_pow₀ (n := _) J1
  have raw := raw q.val (y N) (M N) V P ((by decide : 4≤32).trans m32) env g.tagAboveSmooth
    (hq.trans g.childUnderWidth) ((hq.trans_lt g.childAboveTag).le) g.widthPrime g.upperTag w
  let error := fun Q : ℕ=>δ*NativeWeightedPooledPrincipal.allowance C q.val (M N) V P/Q.totient
  have allow0 : 0≤NativeWeightedPooledPrincipal.allowance C q.val (M N) V P :=
    sum_nonneg (fun p _=>mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg C0 (rpow_nonneg q0.le _))) (rpow_nonneg (Nat.cast_nonneg _) _))
  have δ0 : 0≤δ := sum_nonneg (fun b _=>abs_nonneg (w b))
  have err0 (Q : ℕ) : 0≤error Q := div_nonneg (mul_nonneg δ0 allow0) (Nat.cast_nonneg _)
  have δle : δ≤B.card := by
    have b := sum_le_sum (fun b h=>weight b h)
    simpa only [sum_const,nsmul_eq_mul,mul_one] using b
  have err (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) : error Q≤m/J^2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right δle allow0) (Nat.cast_nonneg _)).trans (allow j s band q Q hQ)
  have e : markedMean q.val (M N) (fun Q _ _=>(error Q)^2)≤(m/J^2)^2 :=
    (markedMono _ _ _ _ (fun Q hQ _ _ _ _=>pow_le_pow_left₀ (err0 Q) (err Q hQ) 2)).trans
      (markedConst _ _ env (sq_nonneg _))
  have bWeights : (∑b∈B,(w b)^2)≤(B.card:ℝ) := by
    calc
      _ ≤ ∑_b∈B,(1:ℝ) := by
        apply sum_le_sum
        intro b hb
        have t := pow_le_pow_left₀ (abs_nonneg (w b)) (weight b hb) 2
        simpa only [sq_abs,one_pow] using t
      _ = _ := by simp only [sum_const,nsmul_eq_mul,mul_one]
  let T := productEnd (M N) V
  let K := (M N:ℝ)^2+4*Real.pi*((T:ℝ)+1)
  have K0 : 0≤K := add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) pi_pos.le)
    (add_nonneg (Nat.cast_nonneg _) (by norm_num)))
  have sic : largeSievePrice (M N) V U B w≤sourceResidualPrice q.val (y N) (M N) V P := calc
    _ ≤ K*((T.size:ℝ)*((U.card:ℝ)*B.card)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bWeights (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) K0
    _ = _ := by dsimp only [sourceResidualPrice,K,T,U,B];ring
  let den := ((3*M N/4:ℕ):ℝ)*(envSize (M N)*(q.val:ℝ))
  have d0 : 0≤den := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg env.le q0.le)
  have k := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sic (by norm_num : (0:ℝ)≤2)) d0).trans_eq
    (show 2*sourceResidualPrice q.val (y N) (M N) V P/den=2*MainRoutedPooledCells.paidError q.val (y N) (M N) V P by
      simp only [MainRoutedPooledCells.paidError,den,mul_assoc,mul_div_assoc])
  let d := fun Q r t=>discrepancy q.val (y N) (M N) V P w Q r t
  have rawEnergy : markedMean q.val (M N) (fun Q r t=>(d Q r t)^2)≤
      2*largeSievePrice (M N) V U B w/den+2*markedMean q.val (M N) (fun Q _ _=>(error Q)^2) := by
    rw [markedMeanSum q.val (M N) (fun Q r t=>(d Q r t)^2),
      markedMeanSum q.val (M N) (fun Q _ _=>(error Q)^2)]
    simpa only [d,discrepancy,center,den,error,mul_div_assoc] using raw
  have combine := rawEnergy.trans (add_le_add k (mul_le_mul_of_nonneg_left e (by norm_num)))
  have sd : 2*MainRoutedPooledCells.paidError q.val (y N) (M N) V P≤2*(m^2/J^2) :=
    mul_le_mul_of_nonneg_left (sieve j s band q hq) (by norm_num : (0:ℝ)≤2)
  have sq : (m/J^2)^2≤m^2/J^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos Jp) (le_self_pow₀ js (by decide))
  change _ ≤ 4*m^2/J^2
  have total : 2*(m^2/J^2)+2*(m^2/J^2)=4*m^2/J^2 := by ring
  exact combine.trans ((add_le_add sd (mul_le_mul_of_nonneg_left sq (by norm_num))).trans_eq total)

end NativeWeightedRoutedTail
