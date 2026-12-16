module

public import FifthOwnScalarMean
public import FifthOwnGlobalMoment

@[expose] public section

/-! Astra 6.2. Normalization by the actual mean separately for each
rational field in the fifth source experiment. -/
noncomputable section
namespace FifthOwnFibreMoment
open Filter Finset Real FifthOwnFieldCount FifthOwnSource FifthOwnScalarMean
open FifthSourcePairCase FifthIncoming FifthOwnSeparated FifthWindowCase IntegerInputScales
open scoped BigOperators Classical Topology
set_option maxRecDepth 4600

/-- The good scalar flag retains its mass on the actual completed tape.
An exhausted tape was counted as bad in the input probability. -/
theorem proxyLower {j σ D : ℕ} (sp : 0<σ) (jp : 0<j) (u : (Fin D→ℤ)→ℝ)
    (d : ℝ) (dp : 0≤d) (E : (Fin D→ℤ)→Prop) (u0 : ∀a,0≤u a)
    (good : ∀a,¬E a → |u a-d|≤d/64) (rare : probabilityWithExhaustion σ j D E≤1/16) :
    (7/8)*d≤finiteMean σ j D u := by
  let indicator := fun a : Fin D→ℤ => if E a then (1:ℝ) else 0
  let g := fun a : Fin D→ℤ => if E a then (0:ℝ) else 1
  have comp (a) : g a+indicator a=1 := by by_cases h : E a <;> simp [g,indicator,h]
  have totals := meanAdd σ j D g indicator
  simp_rw [comp] at totals
  have bad := probabilityWithExhaustionEq σ j D E
  change probabilityWithExhaustion σ j D E=finiteMean σ j D indicator+1-finiteMean σ j D (fun _ => 1) at bad
  have lg : (15/16:ℝ)≤finiteMean σ j D g := by linarith only [totals,rare,bad]
  have lo := meanMono sp jp (fun a => ((63/64)*d)*g a) u (by
    intro a
    by_cases h : E a
    · simp only [g,if_pos h,mul_zero]; exact u0 _
    · simp only [g,if_neg h,mul_one]
      linarith only [(abs_le.mp (good a h)).1])
  rw [meanScale] at lo
  have bound := mul_le_mul_of_nonneg_left lg (mul_nonneg (by norm_num : (0:ℝ)≤63/64) dp)
  nlinarith only [dp,bound,lo]

private theorem prices : ∀ᶠ N : ℕ in atTop,
    let R := ShortDescent.rate N
    (2*(D N)^(64*((1:ℝ)+2)+1))*exp (-(39*R))≤1/64 ∧
    exp (-(70*R))≤1/16 ∧
    64*exp (-((N.size:ℝ)^10))≤exp (-(2048*H N)) := by
  let α : ℝ := 64*((1:ℝ)+2)+1
  have logBudget := Dtop.eventually (TiltedLimits.logBudget (α+10) (by norm_num : (0:ℝ)<13/100))
  filter_upwards [logBudget,geometry,FifthOwnSeparated.coefficientPrices,
    Dtop.eventually_ge_atTop (exp 1),InputDegreeScale.sizeTop.eventually_ge_atTop 4096] with N charge geo coeff big size
  intro R
  have d1 := geo.1
  have dp := zero_lt_one.trans_le d1
  have l1 : 1≤log (D N) := (log_exp 1).symm.trans_le (log_le_log (exp_pos _) big)
  have pay : (α+10)*log (D N)≤R := charge
  have R1 : 1≤R := coeff.2.2.2.2.1
  have lg2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have κ : 2*(D N)^α≤exp R := by
    rw [←exp_log (by norm_num : (0:ℝ)<2),rpow_def_of_pos dp,←exp_add]
    exact exp_le_exp.mpr (by nlinarith only [pay,l1,lg2])
  have h64 : (64:ℝ)≤exp 6 := by
    have z := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by linarith only [Real.add_one_le_exp 1] : (2:ℝ)≤exp 1) 6
    norm_num only [←exp_nat_mul,Nat.cast_ofNat,mul_one, Nat.reducePow, show (2:ℝ)^6=64 by norm_num] at z
    exact z
  have h16 : (16:ℝ)≤exp 6 := (by norm_num : (16:ℝ)≤64).trans h64
  have bits : 4096≤(N.size:ℝ) := by exact_mod_cast size
  have j1 : 1≤(N.size:ℝ) := by linarith only [bits]
  have twice := mul_le_mul_of_nonneg_right bits (zero_le_one.trans j1)
  have power := pow_le_pow_right₀ j1 (by decide : 2≤10)
  have final : 6+ -((N.size:ℝ)^10)≤ -(2048*H N) := by nlinarith only [twice,power,coeff.2.2.2.1,bits]
  constructor
  · apply (mul_le_mul_of_nonneg_right κ (exp_pos _).le).trans
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<64)).mpr
    rw [←exp_add,mul_comm]
    apply (mul_le_mul_of_nonneg_right h64 (exp_pos _).le).trans
    rw [←exp_add]
    exact exp_le_one_iff.mpr (by linarith only [R1])
  · constructor
    · apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr
      rw [mul_comm]
      apply (mul_le_mul_of_nonneg_right h16 (exp_pos _).le).trans
      rw [←exp_add]
      exact exp_le_one_iff.mpr (by linarith only [R1])
    · exact (mul_le_mul_of_nonneg_right h64 (exp_pos _).le).trans (by rw [←exp_add];exact exp_le_exp.mpr final)

/-- A lower bound for the ordinary probability at every one of the
eligible points, also when the entire rational histogram is exceptional. -/
theorem pointLower (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (n Q r P p y : ℕ) (c e : ℕ→ℤ),
      n+2=mainDegree N → (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P → p≤roughCutoff N → y≤roughCutoff N →
      FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N →
      (∀j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤e j ∧ e j≤1) →
      let f := fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 →
      ∀v∈ownPoints y M V p Q r,
      density N n Q r v/8≤finiteMean (ShortScorePhysicalWidth.sigma N) N.size (n+2) (pointCount N n Q r f v) := by
  filter_upwards [idealScalar rh grh 1 zero_lt_one,ownScalar rh 1 zero_lt_one,prices,coefficientPrices,
    FifthBaseCenter.centerBound,ownDensityFloor rh] with N ideal controls budget sizes centerBound positive
  intro n Q r P p y c e deg rough M V hQ hr hp pc yc anchor digits bits f ev irr mon bd v hv
  let σ := ShortScorePhysicalWidth.sigma N
  let j := N.size
  let d := density N n Q r v
  let u := pointProxy N n Q r 1 f v
  let indicator := pointCount N n Q r f v
  let X := ownRadius N n Q r v
  let h := (FifthSourceUnit.step Q r v).natAbs
  with_reducible
    have pool := @ownMem y M V P p Q r hp v hv
    obtain ⟨_,ab,prim,_,vd,_⟩ := @sourcePointGeometry 1 y M V P Q r 0 hQ hr v pool
    obtain ⟨sta,staL,hcap⟩ := @pointSteps 1 y M V P Q r 0 v pool
    have pos := @FifthSourceUnit.stepPositive 1 y M V P Q r 0 v pool
    have dFloor := positive n P p Q r y deg hQ hr hp v hv
  let k := FifthSourceIdealPair.multiplier Q r v
  let F := FieldIncidences.evaluation f v
  let t := (v.1:ℝ)/v.2
  have kEq : k= -FifthSourceUnit.step Q r v := by simp [k,FifthSourceUnit.step]
  have hEq : k.natAbs=h := by rw [kEq];exact Int.natAbs_neg _
  have kn : k≠0 := by rw [kEq];exact neg_ne_zero.mpr pos.ne'
  have bp : 0<v.2 := (Nat.zero_le _).trans_lt ab
  have bV := denominatorLe vd
  have b2 : V≤2*v.2 := by have b := (denominatorData vd).2.1; omega
  have b2r : (V:ℝ)≤2*v.2 := by exact_mod_cast b2
  have lo : (V:ℝ)/2≤v.2 := by linarith only [b2r]
  have width : ShortScorePhysicalWidth.outer N 1 h v.2 t=X := by
    dsimp only [X,ShortScorePhysicalWidth.outer,ownRadius]
    rw [←deg]
    simp only [h,Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr pos : 0<(FifthSourceUnit.step Q r v:ℝ)),
      Nat.cast_one,div_one,show n+2-1=n+1 by omega,t,FifthRadialDensity.outerWidth]
    ring
  have ah : M*V≤8*h := by
    have sa : -((Q:ℝ)*v.1-(r:ℝ)*v.2)≤|((Q:ℝ)*v.1-(r:ℝ)*v.2)| := neg_le_abs _
    have sh' : (FifthSourceUnit.step Q r v:ℝ)=2*|((Q:ℝ)*v.1-(r:ℝ)*v.2)| := by exact_mod_cast sta
    have hv' : (h:ℝ)=(FifthSourceUnit.step Q r v:ℝ) := by
      simp only [h,Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr pos : 0<(FifthSourceUnit.step Q r v:ℝ))]
    have rr : (M:ℝ)*V≤8*(h:ℝ) := by linarith only [sa,staL,sh',hv']
    exact_mod_cast rr
  have field := fieldPrimeData hQ
  have f3 : 3*M<4*Q := by omega
  have fc := centerBound Q r v.1 v.2 1 h c e field.1.pos f3 field.2.2 (offsetLt hQ hr).le (by decide)
    bp ab.le bV ah (deg ▸ anchor) (deg ▸ digits) bits
  rw [Nat.cast_one,div_one,←deg,width] at fc
  have fc' : |(F:ℝ)|≤X := by
    have cf : |(F:ℝ)|≤X/2 := by simpa only [F,f,FifthSourcePairCase.evaluate] using fc
    linarith only [cf,abs_nonneg (F:ℝ)]
  obtain ⟨jl,degreeSize,sp,_,_,_⟩ := sizes
  have nj : n+2≤N.size := by omega
  have jp : 0<j := (by decide : 0<64).trans_le jl
  with_reducible
    have sq := (samplingPrimeAbove N Q jl degreeSize hQ).2
    have unit0 := @ownBaseUnit n y M V P p Q r N (roughCutoff N) f hp hQ hr pc yc sq rough ev irr mon bd v hv
    have data := controls n Q r P p y c e deg hQ hr hp anchor digits bits v hv
  have unit : h.Coprime F.natAbs := Int.isCoprime_iff_gcd_eq_one.mp unit0.symm
  have eq (a : Fin (n+2)→ℤ) : fieldValue n Q r f v a=(F+k*ScalarCoefficientPlane.target n v.1 v.2 a).natAbs :=
    congrArg Int.natAbs (FifthSourceIdealPair.listedObservation f v a)
  have law := ideal n v.1 v.2 F k deg nj prim ab.le bp lo bV kn (hEq.symm ▸ hcap) (hEq.symm ▸ unit)
  rw [hEq,width] at law
  specialize law fc'
  have I : FibreWeights.mean (CoefficientLaw.raw σ) u≤4*FibreWeights.mean (CoefficientLaw.raw σ) indicator+
      4*(2*((D N)^(64*((1:ℝ)+2)+1)*d)*exp (-(39*ShortDescent.rate N))) := by
    change FibreWeights.mean (CoefficientLaw.raw σ) (fun a => FifthOwnProxy.proxy N h X 1 (fieldValue n Q r f v a))≤
      4*FibreWeights.mean (CoefficientLaw.raw σ) (fun a => FifthRetainedPair.ordinary N (fieldValue n Q r f v a)) + _
    simpa only [eq,X,h,d,density] using law
  have eu := DyadicSearchLaw.originalSigned j σ (n+2) jl sp nj u (fun a =>
    (abs_of_nonneg (proxyUnit _ _ _ _ _).1).le.trans (proxyUnit N h X 1 (fieldValue n Q r f v a)).2)
  have ei := DyadicSearchLaw.originalSigned j σ (n+2) jl sp nj indicator
    (fun a => (abs_of_nonneg (PhysicalSignedPhase.Test.unit (.ordinary (y:=childY N)) _).1).le.trans
      (PhysicalSignedPhase.Test.unit (.ordinary (y:=childY N)) (fieldValue n Q r f v a)).2)
  have dense := proxyLower sp jp u d data.1.le (pointBad N n Q r f v) (fun a => (data.2.1 a).1)
    data.2.2.1 (data.2.2.2.trans budget.2.1)
  have eps : 64*exp (-((j:ℝ)^10))≤d := budget.2.2.trans dFloor
  have pay := mul_le_mul_of_nonneg_right budget.1 data.1.le
  change (2*(D N)^(64*((1:ℝ)+2)+1))*exp (-(39*ShortDescent.rate N))*d≤(1/64)*d at pay
  change |finiteMean σ j (n+2) u-FibreWeights.mean (CoefficientLaw.raw σ) u|≤_ at eu
  change |finiteMean σ j (n+2) indicator-FibreWeights.mean (CoefficientLaw.raw σ) indicator|≤_ at ei
  change 7/8*d≤finiteMean σ j (n+2) u at dense
  change d/8≤finiteMean σ j (n+2) indicator
  have pay' : 2*((D N)^(64*((1:ℝ)+2)+1)*d)*exp (-(39*ShortDescent.rate N))≤d/64 := by
    calc
      _ = (2*(D N)^(64*((1:ℝ)+2)+1))*exp (-(39*ShortDescent.rate N))*d := by ring
      _ ≤ _ := by simpa only [one_div_mul_eq_div] using pay
  have left : finiteMean σ j (n+2) u≤FibreWeights.mean (CoefficientLaw.raw σ) u+d/32 := by
    linarith only [(abs_le.mp eu).2,eps]
  have right : FibreWeights.mean (CoefficientLaw.raw σ) indicator≤finiteMean σ j (n+2) indicator+d/32 := by
    linarith only [(abs_le.mp ei).1,eps]
  have dz : 0≤d := data.1.le
  have I' : FibreWeights.mean (CoefficientLaw.raw σ) u≤
      4*FibreWeights.mean (CoefficientLaw.raw σ) indicator+4*(d/64) :=
    I.trans (add_le_add_right (mul_le_mul_of_nonneg_left pay' (show (0:ℝ)≤4 by norm_num)) _)
  linarith only [I',dense,left,right,dz]

open FifthOwnRationalPopulation

theorem countLower (N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (a : ℝ) (lower : ∀v∈S,a≤actualMean N n (pointCount N n Q r f v)) :
    (S.card:ℝ)*a≤actualMean N n (count N n Q r f S) := by
  change _≤finiteMean _ _ _ (fun c => ∑v∈S,pointCount N n Q r f v c)
  rw [FifthOwnFieldCount.meanSum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum lower

theorem countRange (N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ)) (a : Fin (n+2)→ℤ) :
    0≤count N n Q r f S a ∧ count N n Q r f S a≤(S.card:ℝ) := by
  have limits (v) : 0≤pointCount N n Q r f v a ∧ pointCount N n Q r f v a≤1 :=
    PhysicalSignedPhase.Test.unit (.ordinary (y:=childY N)) _
  refine ⟨sum_nonneg (fun v _ => (limits v).1),?_⟩
  simpa only [FifthOwnFieldCount.count,sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s:=S) (fun v _ => (limits v).2)

theorem countSquare (N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) :
    let Z := count N n Q r f S
    0≤actualMean N n (fun a => (Z a)^2) ∧ actualMean N n (fun a => (Z a)^2)≤(S.card:ℝ)*actualMean N n Z := by
  intro Z
  have low := meanMono sp jp (fun _ : Fin (n+2)→ℤ => 0) (fun a => (Z a)^2) (fun a => sq_nonneg _)
  rw [meanZero] at low
  have cap := meanMono sp jp (fun a => (Z a)^2) (fun a => (S.card:ℝ)*Z a) (by
    intro a
    change (Z a)^2≤(S.card:ℝ)*Z a
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (countRange N n Q r f S a).2 (countRange N n Q r f S a).1)
  rw [meanScale] at cap
  exact ⟨low,cap⟩

/-- Zero over zero contributes zero, corresponding to the identically zero
count in an empty rational box. -/
theorem rareRatio {a T μ M : ℝ} (ap : 0<a) (M0 : 0≤M) (floor : M*(a/8)≤μ) (cap : T≤M*μ) :
    T/μ^2≤8/a := by
  by_cases zero : μ=0
  · rw [zero,zero_pow (by decide : 2≠0),div_zero]
    positivity
  have mp : 0<μ := lt_of_le_of_ne ((mul_nonneg M0 (div_nonneg ap.le (by norm_num))).trans floor) (Ne.symm zero)
  apply (div_le_div_iff₀ (sq_pos_of_pos mp) ap).mpr
  have bound : M*a≤8*μ := by linarith only [floor]
  have mul := mul_le_mul_of_nonneg_right bound mp.le
  have out := mul_le_mul_of_nonneg_right cap ap.le
  nlinarith only [mul,out]

private theorem normalizedAverage (M : ℕ) (E : ℕ→ℕ→Prop) (T μ : ℕ→ℕ→ℝ) (m d a ε : ℝ)
    (mp : 0<m) (dp : 0<d) (ap : 0<a)
    (T0 : ∀Q∈fieldPrimes M,∀r∈offsets M,0≤T Q r)
    (good : ∀Q∈fieldPrimes M,∀r∈offsets M,¬E Q r → m*d/16≤μ Q r)
    (every : ∀Q∈fieldPrimes M,∀r∈offsets M,T Q r/(μ Q r)^2≤8/a)
    (second : originalMean M T/(m*d)^2≤151)
    (bad : originalMean M (fun Q r => if E Q r then 1 else 0)≤ε) (fee : ε≤a) :
    originalMean M (fun Q r => T Q r/(μ Q r)^2)≤38664 := by
  let b := fun Q r => if E Q r then (1:ℝ) else 0
  let fac := 256/(m*d)^2
  have pos := mul_pos mp dp
  have F0 : 0≤fac := div_nonneg (by norm_num) (sq_pos_of_pos pos).le
  have upper := originalMono M (fun Q r => T Q r/(μ Q r)^2) (fun Q r => fac*T Q r+(8/a)*b Q r) (by
    intro Q hQ r hr
    by_cases H : E Q r
    · simp only [b,if_pos H,mul_one]
      exact (every Q hQ r hr).trans (le_add_of_nonneg_left (mul_nonneg F0 (T0 Q hQ r hr)))
    · simp only [b,if_neg H,mul_zero,add_zero]
      have lo := good Q hQ r hr H
      have floor : 0<m*d/16 := div_pos pos (by norm_num)
      have r := div_le_div_of_nonneg_left (T0 Q hQ r hr) (sq_pos_of_pos floor) (pow_le_pow_left₀ floor.le lo 2)
      apply r.trans_eq
      dsimp only [fac]
      ring)
  rw [FifthOwnRationalPopulation.meanAdd,originalScale,originalScale] at upper
  have first : fac*originalMean M T≤256*151 := by
    change 256/(m*d)^2*originalMean M T≤_
    convert mul_le_mul_of_nonneg_left second (by norm_num : (0:ℝ)≤256) using 1
    ring
  have last : (8/a)*originalMean M b≤8 := by
    have q := mul_le_mul_of_nonneg_left (bad.trans fee) (div_nonneg (by norm_num : (0:ℝ)≤8) ap.le)
    exact q.trans_eq (div_mul_cancel₀ 8 ap.ne')
  linarith only [upper,first,last]

/-- The original law with a fresh normalization for every rational fibre.
All estimates use the same base family and the same physical coefficient tape. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
      ∀b : Polynomial (ZMod 2),b.Monic → Irreducible b → b.natDegree=n+2 →
      ∃f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),FifthOwnSource.anchor N n Q r b (f Q r)) ∧
      ∀p,printedWindow N p →
        let M := fieldHeight N
        let Z := fun Q r => FifthOwnSource.sourceCount N n Q r p (f Q r)
        let μ := fun Q r => actualMean N n (Z Q r)
        let T := fun Q r => actualMean N n (fun a => (Z Q r a)^2)
        originalMean M (fun Q r => T Q r/(μ Q r)^2)≤38664 ∧
        originalMean M T/(originalMean M μ)^2≤2416 ∧
        originalMean M (fun Q r => tailChance N n Q r p (f Q r))≤(D N)^(-3*B N) ∧
        originalMean M (fun Q r => shortChance N n Q r p (f Q r))≤(D N)^(-3*B N) := by
  filter_upwards [FifthOwnGlobalMoment.originalLaw rh grh,pointLower rh grh,ownDensityFloor rh,
    FifthSourcePositiveRows.ownDensityNear rh,FifthOwnSource.shape rh,printedWindowOriginalLaw rh,
    coefficientPrices,scaleTop.eventually_ge_atTop 409600,geometry] with N global prob floors near shape populations costs big geo
  have mEq : fieldHeight N=ShortScorePhysicalWidth.fieldM N := rfl
  rw [←mEq] at prob floors near
  intro n deg rough b mon ir bd
  obtain ⟨f,anchors,bounds⟩ := global n deg rough b mon ir bd
  refine ⟨f,anchors,?_⟩
  intro p hp M Z μ T
  obtain ⟨mom,tail,small⟩ := bounds p hp
  refine ⟨?_,mom.2.2.2,tail,small⟩
  let m := actualReference N p
  let d := FifthOwnGlobalMoment.commonDensity N
  let a := exp (-(2048*H N))
  let y := rationalCutoff N
  let S := fun Q r => ownPoints y M (parentV N) p Q r
  have eq (Q r : ℕ) : actualPoints N p Q r=S Q r := FifthOwnSource.samePoints hp.1.pos
  have zs (Q r : ℕ) : Z Q r=count N n Q r (f Q r) (S Q r) := by
    dsimp only [Z,FifthOwnSource.sourceCount];rw [eq]
  obtain ⟨bad,tag,pc,yc,_⟩ := shape p hp
  have pop := (populations p hp).1
  have dp : 0<d := mom.1
  have ap : 0<a := exp_pos _
  have pts (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (v) (hv : v∈S Q r) :
      a/8≤actualMean N n (pointCount N n Q r (f Q r) v) ∧
      d/8≤actualMean N n (pointCount N n Q r (f Q r) v) := by
    obtain ⟨c,e,collapse,home,digits,bits,anchor,form⟩ := anchors Q hQ r hr
    rw [collapse] at anchor form ⊢
    with_reducible
      have low := prob n Q r (p-1) p y c e deg rough hQ hr tag pc yc home digits bits anchor
        (form.symm ▸ ir) (form.symm ▸ mon) (form.symm ▸ bd) v hv
      have fl := floors n (p-1) p Q r y deg hQ hr tag v hv
      have ne := near n (p-1) p Q r y deg hQ hr tag v hv
    have cf : d≤density N n Q r v := ne.2.1
    exact ⟨(div_le_div_of_nonneg_right fl (by norm_num : (0:ℝ)≤8)).trans low,
      (div_le_div_of_nonneg_right cf (by norm_num : (0:ℝ)≤8)).trans low⟩
  have sp := costs.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le costs.1
  have sq (Q r : ℕ) : 0≤T Q r ∧ T Q r≤((S Q r).card:ℝ)*μ Q r := by
    dsimp only [T,μ];rw [zs]
    exact countSquare N n Q r (f Q r) (S Q r) sp jp
  apply normalizedAverage M (actualBad N p) T μ m d a (exp (-(workScale N/200))) pop.positive dp ap
    (fun Q _ r _ => (sq Q r).1) _ _ mom.2.2.1 _ _
  · intro Q hQ r hr good
    with_reducible
      have low := countLower N n Q r (f Q r) (S Q r) (d/8) (fun v hv => (pts Q hQ r hr v hv).2)
    have card := (pop.good Q hQ r hr good).1
    rw [eq] at card
    change m/2≤((S Q r).card:ℝ) at card
    dsimp only [μ];rw [zs]
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right card dp.le] : m*d/16≤((S Q r).card:ℝ)*(d/8)) low
  · intro Q hQ r hr
    with_reducible
      have low := countLower N n Q r (f Q r) (S Q r) (a/8) (fun v hv => (pts Q hQ r hr v hv).1)
    apply rareRatio ap (Nat.cast_nonneg (S Q r).card) _ (sq Q r).2
    dsimp only [μ];rw [zs];exact low
  · change actualBadChance N p≤_
    exact bad
  · have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
    have major := mul_le_mul_of_nonneg_right big H0
    change 409600*H N≤workScale N at major
    apply exp_le_exp.mpr
    linarith only [major]

end FifthOwnFibreMoment
#print axioms FifthOwnFibreMoment.pointLower
#print axioms FifthOwnFibreMoment.original
