module

public import OriginalMainMeanNormalization
public import FifthChildAnyModulus

@[expose] public section

/-! Astra 6.2. The true single observation at an original main root,
including fibres with only one eligible point. -/
noncomputable section
namespace OriginalMainScalarObservation

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open ScalarConditioned GaussianFibres OriginalSignedRootTape
open FifthIncomingNormalization MainInternalRational MainInternalPhysicalEndpoint
open scoped Classical BigOperators Topology

set_option maxRecDepth 10000
set_option maxHeartbeats 2800000

theorem actual {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) {s : ZMod q} (hs : admissible q Q r s) {v : ℕ×ℕ} (hv : PointData q y M V Q r s v) :
    let R := FifthChildAnyModulus.scalarRoot f q2 hs hv
    let t := ScalarCoefficientPlane.target n v.1 v.2
    R.q=(q:ℤ) ∧ R.h.natAbs=(FifthSourceUnit.step Q r v).natAbs ∧
    R.F=FieldIncidences.evaluation f v ∧
    (∀c,c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s ↔ t c∈R.allowed) ∧
    (∀c,FifthChildPointCase.value q Q r f v c=(R.divide (t c)).natAbs) := by
  intro R t
  refine ⟨rfl,?_,rfl,?_,?_⟩
  · change (FifthSourceIdealPair.multiplier Q r v).natAbs=(FifthSourceUnit.step Q r v).natAbs
    rw [FifthSourceUnit.step,Int.natAbs_neg]
  · intro c
    let F := sampledForm Q r f (VectorCoefficientLaw.listed c)
    change FieldIncidences.isRoot F q s.val ↔ (q:ℤ)∣FieldIncidences.evaluation f v+
      FifthSourceIdealPair.multiplier Q r v*t c
    rw [←FifthChildAnyModulus.pointSlope hv,←FifthSourceIdealPair.listedObservation]
    exact (FieldIncidences.rootAtSlope F v (FifthChildAnyModulus.denominatorUnit hv)).symm.trans
      Int.ofNat_dvd_left.symm
  · intro c
    unfold FifthChildPointCase.value ScalarConditioned.Root.divide
    rw [FifthSourceIdealPair.listedObservation]
    rfl

theorem gaussianLower {s h : ℝ} (sp : 0<s) (hp : 0<h) (a c : ℝ)
    (flat : thetaError (s/h)≤1/2) (J : Finset ℤ)
    (within : ∀i∈J,|GaussianSlice.pos a h i-c|≤4*s) (f : ℤ→ℝ)
    (positive : ∀i,0≤f i ∧ f i≤1) :
    exp (-(16*Real.pi))*(∑i∈J,f i)/(2*(s/h))≤FibreWeights.mean (GaussianSlice.weight s h a c) f := by
  let w := GaussianSlice.weight s h a c
  let g := exp (-(16*Real.pi))
  have w0 : ∀i,0≤w i := fun _ => (exp_pos _).le
  obtain ⟨ws,lo,hi⟩ := GaussianSlice.scaleBounds sp hp a c flat
  have v : ∀i,|f i|≤1 := fun i => by rw [abs_of_nonneg (positive i).1];exact (positive i).2
  have sum := CoefficientLaw.boundedMul ws w0 f v
  have term (i : ℤ) (hi : i∈J) : g*f i≤w i*f i := by
    apply mul_le_mul_of_nonneg_right _ (positive i).1
    have width : |(GaussianSlice.pos a h i-c)/s|≤4 := by
      rw [abs_div,abs_of_pos sp,div_le_iff₀ sp]
      exact within i hi
    have u := pow_le_pow_left₀ (abs_nonneg _) width 2
    rw [sq_abs] at u
    change exp (-(16*Real.pi))≤exp (-Real.pi*((GaussianSlice.pos a h i-c)/s)^2)
    rw [exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left u pi_pos.le]
  have num := sum_le_sum (s:=J) term
  rw [←mul_sum] at num
  have lower := num.trans (sum.sum_le_tsum J
    (fun i _ => mul_nonneg (w0 i) (positive i).1))
  have mass := (half_pos (div_pos sp hp)).trans_le lo
  have nz : 0≤g*(∑i∈J,f i) := mul_nonneg (exp_pos _).le (sum_nonneg (fun i _ => (positive i).1))
  have price := div_le_div_of_nonneg_left nz mass hi
  exact price.trans (div_le_div_of_nonneg_right lower mass.le)

theorem meanLower {ι : Type*} (a b f : ι→ℝ) (l u : ℝ)
    (lp : 0<l) (up : 0<u) (az : ∀i,0≤a i) (bz : ∀i,0≤b i)
    (sa : Summable a) (sb : Summable b) (bp : 0<∑'i,b i)
    (low : ∀i,l*b i≤a i) (high : ∀i,a i≤u*b i) (fpos : ∀i,0≤f i ∧ f i≤1) :
    (l/u)*FibreWeights.mean b f≤FibreWeights.mean a f := by
  have fm (i) : |f i|≤1 := by rw [abs_of_nonneg (fpos i).1]; exact (fpos i).2
  have sfa := CoefficientLaw.boundedMul sa az f fm
  have sfb := CoefficientLaw.boundedMul sb bz f fm
  have sLow : Summable (fun i => (l*b i)*f i) := by simpa only [←mul_assoc] using sfb.mul_left l
  have lo := sLow.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right (low i) (fpos i).1) sfa
  have hi := sa.tsum_le_tsum high (sb.mul_left u)
  have ap : 0<∑'i,a i := (mul_pos lp bp).trans_le (by
    rw [←tsum_mul_left]
    exact (sb.mul_left l).tsum_le_tsum low sa)
  have num (i) : (l*b i)*f i=l*(b i*f i) := by ring
  simp_rw [num,tsum_mul_left] at lo hi
  have fz : 0≤l*(∑'i,b i*f i) := mul_nonneg lp.le (tsum_nonneg (fun i => mul_nonneg (bz i) (fpos i).1))
  calc
    _ = (l*(∑'i,b i*f i))/(u*(∑'i,b i)) := by
      unfold FibreWeights.mean
      field_simp [up.ne',bp.ne']
    _ ≤ (l*(∑'i,b i*f i))/(∑'i,a i) := div_le_div_of_nonneg_left fz ap hi
    _ ≤ _ := div_le_div_of_nonneg_right lo ap.le

theorem scalarLower {n : ℕ} (v : ℕ×ℕ) (vb : 0<v.2) (prim : v.1.Coprime v.2)
    {σ : ℝ} (sp : 1≤σ) (R : Root)
    (fine : FifthSourceIdealPair.scalarError v σ<1)
    (factor : (1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
      (1-FifthSourceIdealPair.scalarError v σ)^(n+1)≤2)
    (f : ℤ→ℝ) (range : ∀j,0≤f j ∧ f j≤1) :
    let S := FifthSourceIdealPair.scalarWidth n v σ
    (1/2:ℝ)*FibreWeights.mean (R.gaussianWeight S) (fun i => f (R.value i))≤
      FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2) R.allowed
        (fun j => f (R.divide j)) := by
  intro S
  obtain ⟨u,w,bez⟩ := prim.isCoprime
  let t := ScalarCoefficientPlane.target n v.1 v.2
  let B := ScalarCoefficientPlane.lineWeight n v.1 v.2 σ
  let A := CoefficientLaw.mass (CoefficientLaw.raw σ) t
  let C := KernelSmoothing.scaleProduct σ (LinearCoefficientFibre.columns (n+1) (LinearCoefficientFibre.realLine v.1 v.2))
  let e := FifthSourceIdealPair.scalarError v σ
  let l := (1-e)^(n+1)
  let h := (1+e)^(n+1)
  let g := fun j => f (R.divide j)
  have σp := zero_lt_one.trans_le sp
  have br : 0<(v.2:ℝ) := Nat.cast_pos.mpr vb
  have bp : 0<(v.2:ℤ) := Int.natCast_pos.mpr vb
  have Sp : 0<S := mul_pos σp (mul_pos (pow_pos br _) (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have e0 : 0≤e := thetaErrorNonneg (div_pos σp
    (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos br))))
  have lp : 0<l := pow_pos (sub_pos.mpr fine) _
  have hp : 0<h := pow_pos (by linarith only [e0]) _
  have sbounds (j : ℤ) : l*B j≤A j ∧ A j≤h*B j :=
    ScalarCoefficientPlane.actualBounds n v.1 v.2 u w bp bez σp fine j
  have raws := CoefficientLaw.summable (k:=n+2) sp
  have raw0 : ∀c : Fin (n+2)→ℤ,0≤CoefficientLaw.raw σ c := fun _ => (exp_pos _).le
  have As : Summable A := CoefficientLaw.massSummable t _ raws raw0
  have Apos (j : ℤ) : 0<A j := by
    obtain ⟨x,hx⟩ := ScalarCoefficientPlane.targetOnto n v.1 v.2 u w bp.ne' bez j
    let v' : {c // t c=j} := ⟨x,hx⟩
    exact FibreWeights.positive (raws.subtype _) (fun _ => (exp_pos _).le) (j:=v') (exp_pos _)
  have Bpos (j : ℤ) : 0<B j := pos_of_mul_pos_right ((Apos j).trans_le (sbounds j).2) hp.le
  have Bs : Summable B := Summable.of_nonneg_of_le (fun j => (Bpos j).le)
    (fun j => (le_div_iff₀ lp).mpr ((mul_comm _ _).le.trans (sbounds j).1)) (As.div_const l)
  have ma0 (j : ℤ) : 0≤R.allowed.indicator A j := by
    by_cases hj : j∈R.allowed <;> simp [Set.indicator,hj,(Apos j).le]
  have mb0 (j : ℤ) : 0≤R.allowed.indicator B j := by
    by_cases hj : j∈R.allowed <;> simp [Set.indicator,hj,(Bpos j).le]
  have smA := As.indicator R.allowed
  have smB := Bs.indicator R.allowed
  have mbp : 0<∑'j,R.allowed.indicator B j := FibreWeights.positive smB mb0
    (j:=R.j₀) (by rw [Set.indicator_of_mem (show R.j₀∈R.allowed from ⟨R.x₀,R.base⟩)];exact Bpos R.j₀)
  have dlo (j : ℤ) : l*R.allowed.indicator B j≤R.allowed.indicator A j := by
    by_cases hj : j∈R.allowed <;> simp [Set.indicator,hj,(sbounds j).1]
  have dhi (j : ℤ) : R.allowed.indicator A j≤h*R.allowed.indicator B j := by
    by_cases hj : j∈R.allowed <;> simp [Set.indicator,hj,(sbounds j).2]
  have Cpos : 0<C := pos_of_mul_pos_left (Bpos 0) (exp_pos _).le
  have ff (j : ℤ) : |g j|≤1 := by rw [abs_of_nonneg (range _).1];exact (range _).2
  rw [FibreWeights.conditioned_eq t _ raws raw0 R.allowed g ff]
  have weight : FibreWeights.mean (R.allowed.indicator B) g=FibreWeights.mean (R.gaussianWeight S) (fun i => f (R.value i)) := by
    rw [R.support,FibreReindex.rangeMean R.label R.labelInj]
    simp_rw [show ∀i,g (R.label i)=f (R.value i) from fun i => by dsimp only [g];rw [R.divideLabel]]
    have eq : (fun i => B (R.label i))=(fun i => C*R.gaussianWeight S i) := by
      funext i
      change C*gaussian S (R.label i)=_
      rw [R.gaussianLabel S Sp]
    rw [eq,FibreReindex.scaleMean Cpos.ne']
  have price := meanLower (R.allowed.indicator A) (R.allowed.indicator B) g l h lp hp ma0 mb0 smA smB mbp dlo dhi (fun _ => range _)
  have r : (1/2:ℝ)≤l/h := (le_div_iff₀ hp).mpr (by
    have z := (div_le_iff₀ lp).mp factor
    linarith only [z])
  have mz : 0≤FibreWeights.mean (R.allowed.indicator B) g :=
    div_nonneg (tsum_nonneg (fun _ => mul_nonneg (mb0 _) (range _).1)) mbp.le
  rw [←weight]
  exact (mul_le_mul_of_nonneg_right r mz).trans price

theorem oriented (R : Root) (S : ℝ) (f : ℤ→ℝ) :
    FibreWeights.mean (R.gaussianWeight S) (fun i => f (R.value i))=
      FibreWeights.mean (GaussianSlice.weight (FifthSourceIdealPair.dividedWidth R S)
        R.h.natAbs R.x₀ (FifthSourceIdealPair.center R))
        (fun i => f (PhysicalCentralRows.physical R.x₀ R.h.natAbs i)) := by
  let e := PhysicalScalarException.flip R.h R.hn
  have eq (i : ℤ) : R.value (e i)=PhysicalCentralRows.physical R.x₀ R.h.natAbs i :=
    PhysicalScalarException.orientValue R i
  have weight (i : ℤ) :
      R.gaussianWeight S (e i)=GaussianSlice.weight (FifthSourceIdealPair.dividedWidth R S)
        R.h.natAbs R.x₀ (FifthSourceIdealPair.center R) i := by
    unfold ScalarConditioned.Root.gaussianWeight
    rw [eq]
    simp only [FifthSourceIdealPair.center,FifthSourceIdealPair.dividedWidth,GaussianSlice.weight,
      GaussianSlice.pos,PhysicalCentralRows.physical,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,
      Int.cast_mul,Int.cast_natCast]
    push_cast
    rfl
  unfold FibreWeights.mean
  congr 1
  · rw [←e.tsum_eq (fun i => R.gaussianWeight S i*f (R.value i))]
    exact tsum_congr (fun i => by rw [weight,eq])
  · rw [←e.tsum_eq (R.gaussianWeight S)]
    exact tsum_congr weight

theorem rootLaw {n q y M V Q r : ℕ} [Fact q.Prime] {σ : ℝ}
    (f : FieldIncidences.Form (n+2)) (q2 : 2<q) {s : ZMod q} (hs : admissible q Q r s)
    {v : ℕ×ℕ} (hv : PointData q y M V Q r s v) (F : ℕ→ℝ) :
    let R := FifthChildAnyModulus.scalarRoot f q2 hs hv
    let t := ScalarCoefficientPlane.target n v.1 v.2
    FibreWeights.conditioned (CoefficientLaw.raw σ) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (fun c => F (FifthChildPointCase.value q Q r f v c))=
    FibreWeights.conditioned (CoefficientLaw.raw σ) t R.allowed (fun j => F (R.divide j).natAbs) := by
  intro R t
  obtain ⟨_,_,_,support,value⟩ := actual f q2 hs hv
  unfold FibreWeights.conditioned
  congr 1
  · apply tsum_congr
    intro x
    change _ * (FifthChildRootLaw.event f s).indicator (fun c => F (FifthChildPointCase.value q Q r f v c)) x =
      _ * R.allowed.indicator (fun j => F (R.divide j).natAbs) (t x)
    by_cases hx : x∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem ((support x).mp hx),value]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (fun h => hx ((support x).mpr h))]
  · apply tsum_congr
    intro x
    change _ * (FifthChildRootLaw.event f s).indicator (fun _ => (1:ℝ)) x =
      _ * R.allowed.indicator (fun _ => (1:ℝ)) (t x)
    by_cases hx : x∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem ((support x).mp hx)]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (fun h => hx ((support x).mpr h))]

/-- A lower count in the actual scalar progression gives a lower mean under
the original ideal field law on its true public root. -/
theorem idealAt {n q y M V Q r : ℕ} [Fact q.Prime] {σ : ℝ} (sp : 1≤σ)
    (f : FieldIncidences.Form (n+2)) (q2 : 2<q) {s : ZMod q} (hs : admissible q Q r s)
    {v : ℕ×ℕ} (hv : PointData q y M V Q r s v)
    (fine : FifthSourceIdealPair.scalarError v σ<1)
    (factor : (1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
      (1-FifthSourceIdealPair.scalarError v σ)^(n+1)≤2)
    (F : ℕ→ℝ) (range : ∀j,0≤F j ∧ F j≤1) (J : Finset ℤ) :
    let R := FifthChildAnyModulus.scalarRoot f q2 hs hv
    let S := FifthSourceIdealPair.scalarWidth n v σ
    let T := FifthSourceIdealPair.dividedWidth R S
    let h := (R.h.natAbs:ℝ)
    let c := FifthSourceIdealPair.center R
    thetaError (T/h)≤1/2 →
    (∀i∈J,|GaussianSlice.pos R.x₀ h i-c|≤4*T) →
    exp (-(16*Real.pi))*(∑i∈J,F (PhysicalCentralRows.physical R.x₀ R.h.natAbs i).natAbs)/(4*(T/h))≤
      FibreWeights.conditioned (CoefficientLaw.raw σ) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
        (fun a => F (FifthChildPointCase.value q Q r f v a)) := by
  intro R S T h c flat within
  let F' := fun j : ℤ => F j.natAbs
  have vb := (Nat.zero_le _).trans_lt hv.below
  have vb' : 0<(v.2:ℝ) := Nat.cast_pos.mpr vb
  have Sp : 0<S := mul_pos (zero_lt_one.trans_le sp)
    (mul_pos (pow_pos vb' _) (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have hp : 0<h := Nat.cast_pos.mpr (Int.natAbs_pos.mpr R.hn)
  have Tp : 0<T := div_pos (mul_pos Sp (by simpa only [h,Nat.cast_natAbs,Int.cast_abs] using hp))
    (Int.cast_pos.mpr R.qpos)
  have g := gaussianLower Tp hp R.x₀ c flat J within
    (fun i => F' (PhysicalCentralRows.physical R.x₀ R.h.natAbs i)) (fun _ => range _)
  have tilt := scalarLower v vb hv.primitive sp R fine factor F' (fun _ => range _)
  dsimp only at tilt
  rw [oriented R S F'] at tilt
  rw [rootLaw f q2 hs hv F]
  refine ((mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤1/2)).trans tilt).trans_eq' ?_
  dsimp only [F']
  ring

def scalarConstant (δ : ℝ) := exp (-(16*Real.pi))*δ/8

/-- Transfer the actual scalar ordinary count to the completed original law.
The remaining scalar-analytic input is exactly the smooth count on one native
finite progression window, before any coefficient sampling. -/
theorem originalAt (rh : RiemannHypothesis) (δ : ℝ) (δp : 0<δ) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    let θ := OriginalMainRootedResidual.printedTheta N e
    ∀Q (hQ : Q∈fieldPrimes (M N)) r (hr : r∈offsets (M N)),∀s : ZMod q,∀hs : admissible q Q r s,
    ∀(f : FieldIncidences.Form (n+2)),∀v : ℕ×ℕ,
    ∀hv : v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
    let vd : FifthChildAlgebra.PointData q (y N) (M N) (internalWidth N e) Q r s v := by
      with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) (internalWidth N e) Q r s hQ hr v hv
    letI : Fact q.Prime := ⟨pr⟩
    ∀q2 : 2<q,
    let R := FifthChildAnyModulus.scalarRoot f q2 hs vd
    let σ := ShortScorePhysicalWidth.sigma N
    let S := FifthSourceIdealPair.scalarWidth n v σ
    let T := FifthSourceIdealPair.dividedWidth R S
    let h := (R.h.natAbs:ℝ)
    let c := FifthSourceIdealPair.center R
    let d := MainInternalPointReference.density N e q Q r θ v
    let F := ScalarPopulations.ordinary (2^next N e θ)
    let J := GaussianSlice.window T h R.x₀ c 4
    δ*d*(T/h)≤∑i∈J,F (PhysicalCentralRows.physical R.x₀ R.h.natAbs i).natAbs →
    scalarConstant δ*d≤finiteMean N.size σ (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (fun x => F (FifthChildPointCase.value q Q r f v x)) := by
  let α := scalarConstant δ
  have αp : 0<α := div_pos (mul_pos (exp_pos _) δp) (by norm_num)
  filter_upwards [OriginalMainNearTape.transfer,MainInternalPointReference.point rh,
    FifthChildRootLaw.width,FifthChildAlgebra.actualRanges, OriginalMainRootedResidual.printedStep,
    FifthOwnSeparated.coefficientPrices,InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (max 1 (-log α))] with
    N tape bounds wide ranges printed coeff big late
  intro n e q deg elo ehi pr _qL qU θ Q hQ r hr s hs f v hv vd q2 R σ S T h c d F J count
  letI : Fact q.Prime := ⟨pr⟩
  obtain ⟨θp,θU,ne,_⟩ := printed e elo ehi
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vd.below
  have Vb : v.2≤parentV N :=
    (denominatorLe vd.denominator).trans ((widthRange elo ehi).2.trans ranges.widthHigh)
  have t0 : 0≤(v.1:ℝ) := Nat.cast_nonneg _
  have tt : (v.1:ℝ)≤v.2 := Nat.cast_le.mpr vd.below.le
  have vb' : 0<(v.2:ℝ) := Nat.cast_pos.mpr vb
  have jr : 2000≤(N.size:ℝ) := Nat.cast_le.mpr big
  have nSmall : n+2≤N.size := by
    rw [deg]
    exact (by omega : mainDegree N≤8*mainDegree N).trans coeff.2.1
  have sp : (1:ℝ)≤σ := Nat.one_le_cast.mpr coeff.2.2.1
  have fit := FifthOwnProxyLaw.kernelFactor jr nSmall t0 tt vb' (FifthOwnProxyLaw.sigmaBound Vb jr)
  have qY : q≤childY N := qU.trans (Nat.pow_le_pow_right (by decide) ehi)
  have Sσ : (σ:ℝ)≤S := le_mul_of_one_le_right (zero_le_one.trans sp)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := _) (Nat.one_le_cast.mpr vb))
      (FifthHighEndpoint.rowLower (by omega) _))
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have hp : 0<h := Nat.cast_pos.mpr (Int.natAbs_pos.mpr R.hn)
  have sh : T/h=S/(q:ℝ) := by
    have qR : R.q=(q:ℤ) := rfl
    change (S*(R.h.natAbs:ℝ)/(R.q:ℝ))/h=S/q
    rw [qR,Int.cast_natCast]
    change S*h/(q:ℝ)/h=S/q
    field_simp [hp.ne',qp.ne']
  have large : 2≤T/h := by
    rw [sh]
    exact (wide q pr.pos qY).1.trans (div_le_div_of_nonneg_right Sσ qp.le)
  have flat : thetaError (T/h)≤1/2 :=
    (thetaErrorAntitone (by norm_num : (0:ℝ)<2) large).trans GaussianContent.flatTwo
  have range (i : ℕ) : 0≤F i ∧ F i≤1 := (PhysicalSignedPhase.Test.unit (.ordinary (y:=2^next N e θ)) i)
  have ideal := idealAt sp f q2 hs vd fit.1 fit.2 F range J flat
    (fun i hi => (GaussianSlice.windowIff hp _).mp hi)
  let G := fun x => F (FifthChildPointCase.value q Q r f v x)
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let I := FibreWeights.conditioned (CoefficientLaw.raw σ) id E G
  have Th : 0<T/h := (by norm_num : (0:ℝ)<2).trans_le large
  have rate : 2*α*d≤I := by
    have z0 := (exp_pos (-(16*Real.pi))).le
    have n0 : 0≤4*(T/h) := mul_nonneg (by norm_num) Th.le
    have p := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left count z0) n0
    have eq : (exp (-(16*Real.pi))*(δ*d*(T/h)))/(4*(T/h))=2*α*d := by
      dsimp only [α,scalarConstant]
      have Tp : 0<T := by have z := (lt_div_iff₀ hp).mp Th; simpa only [zero_mul] using z
      field_simp [Tp.ne',hp.ne']
      ring
    rw [eq] at p
    have pIdeal : exp (-(16*Real.pi))*(∑i∈J,F (PhysicalCentralRows.physical R.x₀ R.h.natAbs i).natAbs)/(4*(T/h))≤I := by
      with_reducible exact ideal
    exact p.trans pIdeal
  have dL : exp (-(965/1000:ℝ)*H N)≤d := by
    with_reducible exact bounds e q θ elo ehi θp θU ne pr.pos qU Q hQ r hr s v hv
  have debt : (exp (-H N))^2≤α*exp (-(965/1000:ℝ)*H N) := by
    rw [pow_two,←exp_add,←exp_log αp,←exp_add,exp_le_exp]
    linarith only [(le_max_left _ _).trans late,(le_max_right _ _).trans late]
  have transfer := tape n q Q r deg q2 qY f s hs G (fun x => by
    have z := range (FifthChildPointCase.value q Q r f v x)
    exact (abs_of_nonneg z.1).le.trans z.2)
  have bound := (abs_le.mp transfer.2.2).1
  change -((exp (-H N))^2)≤finiteMean N.size σ E G-I at bound
  have pay := debt.trans (mul_le_mul_of_nonneg_left dL αp.le)
  change α*d≤finiteMean N.size σ E G
  linarith only [bound,rate,pay]

end OriginalMainScalarObservation

#print axioms OriginalMainScalarObservation.actual
#print axioms OriginalMainScalarObservation.gaussianLower

#print axioms OriginalMainScalarObservation.scalarLower

#print axioms OriginalMainScalarObservation.rootLaw
#print axioms OriginalMainScalarObservation.oriented

#print axioms OriginalMainScalarObservation.idealAt

#print axioms OriginalMainScalarObservation.originalAt
