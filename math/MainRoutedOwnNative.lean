module

public import MainRoutedOwnPoint
public import OriginalMainNearGeometry

@[expose] public section

/-! Astra 6.2. Ordinary scalar means and native pairs at the actual
unmarked points of the first three printed main-source routes. -/
noncomputable section
namespace MainRoutedOwnNative
open Filter Real Finset FifthWindowCase FifthIncoming IntegerInputScales
open MainRoutedSchedule hiding radius
open MainInternalRational MainInternalPhysicalEndpoint
open MainRoutedOwnPoint OriginalMainLocalCount OriginalMainCalibration
open FifthOwnRationalPopulation (fieldHeight physical timeTop)
open OriginalMainOrdinaryWindows OriginalMainScalarObservation
open GaussianFibres ScalarConditioned
open scoped Classical Topology BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

/-- Physical point data read from the actual rational numerator and denominator. -/
theorem geometryAt {N p Q r : ℕ} {win : Fin 5}
    (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N)) (hr : r∈offsets (fieldHeight N))
    {v : ℕ×ℕ} (hv : v∈MainRoutedRaw.rationalPoints N win p Q r) :
    let V := sourceWidth N win
    let h := step Q r v
    0<v.2 ∧ v.1≤v.2 ∧ v.1.Coprime v.2 ∧ (V:ℝ)/2≤v.2 ∧ v.2≤V ∧
      0≤(v.1:ℝ)/v.2 ∧ (v.1:ℝ)/v.2≤11/12 ∧
      0<h ∧ h≤fieldHeight N*V ∧ fieldHeight N*v.2≤8*h := by
  intro V h
  obtain ⟨_,ab,prim,sharp,bv,k,hk,eq⟩ := physical pp.pos hQ hr hv
  obtain ⟨kp,kl,kh,_,_⟩ := tagData (q:=1) pp.pos hk
  change fieldHeight N*V≤16*(p*k) at kl
  change 8*(p*k)≤fieldHeight N*V at kh
  have eqI : (Q:ℤ)*v.1+((p*k:ℕ):ℤ)=(r:ℤ)*v.2 := by exact_mod_cast eq
  have mulEq : FifthSourceIdealPair.multiplier Q r v= -2*((p*k:ℕ):ℤ) := by
    unfold FifthSourceIdealPair.multiplier
    linarith only [eqI]
  have hEq : h=2*(p*k) := by
    dsimp only [h,step]
    rw [mulEq,Int.natAbs_mul]
    rfl
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt ab
  have bU : v.2≤V := denominatorLe bv
  have bL : (V:ℝ)/2≤v.2 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have hl := (denominatorData bv).2.1
    exact_mod_cast (show V≤v.2*2 by omega)
  have t0 : 0≤(v.1:ℝ)/v.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have t1 : (v.1:ℝ)/v.2≤11/12 := (div_le_iff₀ (Nat.cast_pos.mpr vb)).mpr (by
    have ch : (12:ℝ)*v.1≤11*v.2 := by exact_mod_cast sharp
    linarith only [ch])
  refine ⟨vb,ab.le,prim,bL,bU,t0,t1,?_,?_,?_⟩
  · rw [hEq]
    exact Nat.mul_pos (by decide) (Nat.mul_pos pp.pos kp)
  · rw [hEq]; omega
  · rw [hEq]
    have leV := Nat.mul_le_mul_left (fieldHeight N) bU
    omega

theorem tagMembership {p s : ℕ} (pp : p.Prime) (hp : p∈Ioc (2^(s-1)) (2^s)) :
    p∈sourcePrimes (MainRoutedRational.lowEdge s) := by
  apply mem_filter.mpr
  refine ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,?_⟩,pp⟩
  by_cases hs : s=0
  · subst s
    simp only [pow_zero,mem_Ioc] at hp
    omega
  · have he : 2^s=2*MainRoutedRational.lowEdge s := by
      unfold MainRoutedRational.lowEdge
      conv_lhs => rw [←Nat.sub_add_cancel (by omega : 1≤s),pow_succ]
      ring
    exact (mem_Ioc.mp hp).2.trans_eq he

theorem pointUnit :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (win : Fin 5) (p Q r : ℕ),
    win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (A : FixedBase N n Q r) (v : ℕ×ℕ),v∈MainRoutedRaw.rationalPoints N win p Q r →
    IsCoprime (FieldIncidences.evaluation A.form v) (FifthSourceUnit.step Q r v) := by
  filter_upwards [MainRoutedMarked.nonzeroRoute,actualBands,FifthOwnSource.prices,
    FifthOwnSeparated.coefficientPrices] with N routes bands py coeff
  intro n win p Q r early tag rough hQ hr A v hv
  obtain ⟨pp,s,bs,hp⟩ := tag
  have mem := tagMembership pp hp
  have eTop := (routes win early).2.2.2
  have pS : p≤FifthOwnSeparated.roughCutoff N :=
    (mem_Ioc.mp hp).2.trans ((bands win s bs).routeUpper.trans (Nat.pow_le_pow_right (by decide) eTop))
  have hi := (FifthOwnSeparated.samplingPrimeAbove N Q coeff.1 coeff.2.1 hQ).2
  have own : v∈FifthSourcePairCase.ownPoints (FifthOwnRationalPopulation.rationalCutoff N)
      (fieldHeight N) (sourceWidth N win) p Q r := by
    rw [←FifthOwnSource.samePoints pp.pos]
    exact hv
  exact FifthSourcePairCase.ownBaseUnit A.form mem hQ hr pS py.2.1 hi rough
    A.evaluation A.binary A.monic A.degree own

theorem center :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (win : Fin 5) (p Q r : ℕ),
    n+2=mainDegree N → p.Prime →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (A : FixedBase N n Q r) (v : ℕ×ℕ),v∈MainRoutedRaw.rationalPoints N win p Q r →
    |(FieldIncidences.evaluation A.form v:ℝ)|≤radius N Q r v/2 := by
  filter_upwards [FifthBaseCenter.centerAt] with N centers
  intro n win p Q r degree pp hQ hr A v hv
  obtain ⟨vb,ab,_,_,_,_,_,_,_,bs⟩ := geometryAt pp hQ hr hv
  have Hq : 3*ShortScorePhysicalWidth.fieldM N<4*Q := by
    have h₁ := (fieldPrimeData hQ).2.1
    change 3*fieldHeight N<4*Q
    omega
  have H := centers Q r v.1 v.2 1 (step Q r v) A.c A.b (fieldPrimeData hQ).1.pos
    Hq (fieldPrimeData hQ).2.2 (offsetLt hQ hr).le (by decide) vb ab bs
    A.anchor A.digits A.bits
  simpa only [FixedBase.form,FifthSourcePairCase.evaluate,degree,Nat.cast_one,div_one,radius] using H

def density (N : ℕ) (win : Fin 5) (Q r : ℕ) (v : ℕ×ℕ) : ℝ :=
  SmoothRatios.Ψ (childCeiling N win) ⌊radius N Q r v⌋₊/⌊radius N Q r v⌋₊

def ordinary (N n : ℕ) (win : Fin 5) (Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) : ℝ :=
  ScalarPopulations.ordinary (childCeiling N win) (FifthOwnFieldCount.fieldValue n Q r f v a)

theorem trueScalarMean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (win : Fin 5) (p Q r : ℕ),
    n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (A : FixedBase N n Q r) (v : ℕ×ℕ),v∈MainRoutedRaw.rationalPoints N win p Q r →
    exp (-(965/1000:ℝ)*H N)≤density N win Q r v ∧
    scalarConstant (1/512)*density N win Q r v≤
      FifthOwnFieldCount.finiteMean (ShortScorePhysicalWidth.sigma N) N.size (n+2)
        (ordinary N n win Q r A.form v) := by
  let α := scalarConstant (1/512)
  have αp : 0<α := div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num)
  filter_upwards [MainRoutedMarked.nonzeroRoute,pointUnit,center,
    OriginalMainOrdinaryScalarLower.nativeRows rh grh, MainInternalPhysicalEndpoint.retained rh 0 le_rfl,
    OriginalMainScalarBad.width,FifthChildAlgebra.actualRanges,FifthOwnSeparated.coefficientPrices,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,timeTop.eventually_ge_atTop (max 1 (-log α))]
    with N routes unit cent rows ref width ranges coeff big late
  intro n win p Q r degree early tag rough hQ hr A v hv
  let e := levelBits N (route win)
  let σ := ShortScorePhysicalWidth.sigma N
  let h := step Q r v
  let X := radius N Q r v
  let T := X/(8*(N.size:ℝ)^11)
  let t := (v.1:ℝ)/v.2
  obtain ⟨elo,ehi,enext,_⟩ := routes win early
  obtain ⟨vb,ab,prim,bL,bU,t0,tU,hp,hV,_⟩ := geometryAt tag.1 hQ hr hv
  have hn : FifthSourceIdealPair.multiplier Q r v≠0 := Int.natAbs_pos.mp hp
  let R := MainRoutedOwnScalar.unmarked (FieldIncidences.evaluation A.form v)
    (FifthSourceIdealPair.multiplier Q r v) hn
  let S := FifthSourceIdealPair.scalarWidth n v (σ:ℝ)
  let c := FifthSourceIdealPair.center R
  let a := PhysicalCentralRows.residue (reflect c*R.x₀) h
  let z := childCeiling N win
  let G := ScalarPopulations.ordinary z
  have qE : (1:ℕ)≤2^e := Nat.pow_pos (by decide)
  have t1 : t≤1 := tU.trans (by norm_num)
  obtain ⟨_,Xp,large,_,_⟩ := width e 1 h v.2 (61/50) t elo ehi
    (by norm_num) (by norm_num) enext (by decide) qE hp hV bL bU t0 t1
  have cl : |c|≤X/2 := by
    simpa only [FifthSourceIdealPair.center,c,R,MainRoutedOwnScalar.unmarked,Int.cast_one,div_one] using
      cent n win p Q r degree tag.1 hQ hr A v hv
  have cop := (unit n win p Q r early tag rough hQ hr A v hv).neg_right
  have copR : IsCoprime R.F R.h := by
    change IsCoprime (FieldIncidences.evaluation A.form v) (FifthSourceIdealPair.multiplier Q r v)
    simpa only [FifthSourceUnit.step,neg_neg] using cop
  have rtUnit := Int.isCoprime_iff_gcd_eq_one.mp (FifthSourceIdealPair.dividedUnit R copR)
  change R.x₀.natAbs.gcd R.h.natAbs=1 at rtUnit
  rw [Nat.gcd_comm] at rtUnit
  have reflectS : reflect c=1 ∨ reflect c= -1 := by unfold reflect; split; exact Or.inl rfl; exact Or.inr rfl
  have aUnit : a.Coprime h := by
    have k := FifthSourcePositiveRows.residueUnit (k:=1) hp (by decide) (t:=0)
      rtUnit (show R.h.natAbs=h from rfl) (reflect c) reflectS
    exact (by simpa only [mul_zero,sub_zero,Nat.mul_one,a] using k : h.Coprime a).symm
  change 0<X at Xp
  have dL : exp (-(965/1000:ℝ)*H N)≤density N win Q r v := by
    have x0 : X / (2 * (z:ℝ) ^ (0:ℝ))≤X := by rw [rpow_zero,mul_one]; exact div_le_self Xp.le (by norm_num)
    exact (ref e 1 h v.2 (61/50) t X elo ehi (by norm_num) (by norm_num) enext
      (by decide) qE hp hV bL bU t0 t1 x0 le_rfl).2.2.2
  have d0 : 0≤density N win Q r v := (exp_pos _).le.trans dL
  have native := rows e 1 h v.2 (61/50) t c a elo ehi (by norm_num) (by norm_num) enext
    (by decide) qE hp hV aUnit bL bU t0 t1 cl
  let k := ⌈log (⌊X⌋₊:ℝ)/logCut N e (61/50)⌉₊
  let len := PhysicalCentralRows.length ((N.size:ℝ)*(smallWidth N.size k*T))
  have count := lowerFromRows R.x₀ h k len hp c T (density N win Q r v) G
    (fun m => (PhysicalSignedPhase.Test.unit (.ordinary (y:=z)) m).1)
    native.1 d0 native.2.2.1 native.2.1 native.2.2.2
  have jr : 2000≤(N.size:ℝ) := Nat.cast_le.mpr big
  have Jp : 0<(N.size:ℝ) := (by norm_num : (0:ℝ)<2000).trans_le jr
  have Vb : v.2≤parentV N := bU.trans ((widthRange elo ehi).2.trans ranges.widthHigh)
  have small : n+2≤N.size := by rw [degree]; exact (by omega : mainDegree N≤8*mainDegree N).trans coeff.2.1
  have fit := FifthOwnProxyLaw.kernelFactor jr small (Nat.cast_nonneg v.1)
    (Nat.cast_le.mpr ab) (Nat.cast_pos.mpr vb) (FifthOwnProxyLaw.sigmaBound Vb jr)
  have Tc : FifthSourceIdealPair.dividedWidth R S=T := by
    dsimp only [FifthSourceIdealPair.dividedWidth,S,FifthSourceIdealPair.scalarWidth,T,
      radius,X,ShortScorePhysicalWidth.outer,MainRoutedOwnScalar.unmarked,R]
    simp only [Nat.cast_one,Int.cast_one,div_one]
    rw [←degree, show n+2-1=n+1 by omega]
    change (σ:ℝ)*((v.2:ℝ)^(n+1)*‖EvaluationPlane.row (n+2) ((v.1:ℝ)/v.2)‖)*(h:ℝ)=
      (8*(N.size:ℝ)^11*(σ:ℝ)*(h:ℝ)*(v.2:ℝ)^(n+1)*
        ‖EvaluationPlane.row (n+2) ((v.1:ℝ)/v.2)‖)/(8*(N.size:ℝ)^11)
    field_simp [Jp.ne']
  have flat : thetaError (T/(h:ℝ))≤1/2 :=
    (thetaErrorAntitone (by norm_num : (0:ℝ)<2) large).trans GaussianContent.flatTwo
  have debt : 2*exp (-((N.size:ℝ)^10))≤α*density N win Q r v := by
    apply le_trans _ (mul_le_mul_of_nonneg_left dL αp.le)
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_log αp,←exp_add,←exp_add,exp_le_exp]
    have j2 : (N.size:ℝ)^2≤(N.size:ℝ)^10 := pow_le_pow_right₀ (by linarith only [jr]) (by decide)
    have jH : H N≤N.size := coeff.2.2.2.1
    have pay := (le_max_right 1 (-log α)).trans late
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith only [j2,jH,pay,lg,jr,sq_nonneg ((N.size:ℝ)-2)]
  have checked := MainRoutedOwnScalar.finiteAt A.form v vb prim hn coeff.1 coeff.2.2.1 small
    fit.1 fit.2 z (1/512) (density N win Q r v)
  change thetaError (FifthSourceIdealPair.dividedWidth R S/(h:ℝ))≤1/2 →
    (1/512:ℝ)*density N win Q r v*(FifthSourceIdealPair.dividedWidth R S/(h:ℝ))≤
      ∑i∈GaussianSlice.window (FifthSourceIdealPair.dividedWidth R S) h R.x₀ c 4,
        G (PhysicalCentralRows.physical R.x₀ h i).natAbs → _ at checked
  rw [Tc] at checked
  exact ⟨dL, checked flat count debt⟩

end MainRoutedOwnNative
#print axioms MainRoutedOwnNative.trueScalarMean
