module

public import MainRoutedEarlyPointPrices
public import OriginalScalarShiftTypical

@[expose] public section

/-! Astra 6.2. A physical main incoming denominator reference at the same
prime denominator as the actual point. -/
noncomputable section
namespace NativeMainIncomingDenominator
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration
open MainRoutedSchedule MainRoutedRational
open OriginalUniformSignedScales PhysicalPointTest FixedContentBand
open AuxiliaryOuterReferences (Site)
open FifthOwnRationalPopulation (rootScale workScale fieldHeight rationalCutoff)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 4200000
set_option maxRecDepth 15500

def refSite {M V : ℕ} (v : Site M V) : Site M V :=
  ⟨M*V,v.b,0,v.pos.trans_le v.high,
    (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num : (1:ℝ)≤8)).trans_eq
      (Nat.cast_mul _ _).symm,
    le_rfl,v.left,v.right,le_rfl,zero_le_one⟩

def edge (N e q b : ℕ) : ℝ :=
  ShortScorePhysicalWidth.outer N q (M N*internalWidth N e) b 0

private theorem rowZero {n : ℕ} (np : 0<n) : ‖EvaluationPlane.row n 0‖=1 := by
  have e : EvaluationPlane.row n 0=EuclideanSpace.single ⟨0,np⟩ (1:ℝ) := by
    ext i
    by_cases h : i=⟨0,np⟩
    · subst i
      simp [EvaluationPlane.row_apply]
    have iz : i.val≠0 := fun j=>h (Fin.ext j)
    have ii : (⟨0,np⟩:Fin n)≠i := Ne.symm h
    simp [EvaluationPlane.row_apply,zero_pow iz,h,ii]
  rw [e,PiLp.norm_single,norm_one]

theorem axisCompare {N e q : ℕ} (np : 0<mainDegree N)
    (v : Site (M N) (internalWidth N e)) :
    let X := ShortScorePhysicalWidth.outer N q v.h v.b v.t
    let E := edge N e q v.b
    X≤(mainDegree N:ℝ)*E ∧ E≤8*X := by
  let n := mainDegree N
  let m := M N
  let V := internalWidth N e
  let C := 8*(N.size:ℝ)^11*(ShortScorePhysicalWidth.sigma N:ℝ)*(v.b:ℝ)^(n-1)/(q:ℝ)
  have C0 : 0≤C := by dsimp only [C]; positivity
  have hp : (v.h:ℝ)≤(m:ℝ)*V := by exact_mod_cast v.high
  have hi : (m:ℝ)*V≤8*(v.h:ℝ) := by linarith only [v.low]
  have lo := FifthHighEndpoint.rowLower np v.t
  have up := FifthHighEndpoint.rowUpper np v.t0 v.t1
  have ex : edge N e q v.b=C*((m:ℝ)*V) := by
    dsimp only [edge,ShortScorePhysicalWidth.outer,C,n,m,V]
    rw [rowZero np,Nat.cast_mul,mul_one]
    ring
  have ax : ShortScorePhysicalWidth.outer N q v.h v.b v.t = C*((v.h:ℝ)*‖EvaluationPlane.row n v.t‖) := by
    dsimp only [ShortScorePhysicalWidth.outer,C,n]
    ring
  dsimp only
  rw [ax,ex]
  constructor
  · have first := mul_le_mul hp up (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    calc
      _ ≤ C*(((m:ℝ)*V)*(n:ℝ)) := mul_le_mul_of_nonneg_left first C0
      _ = _ := by ring
  · have a := le_mul_of_one_le_right (Nat.cast_nonneg v.h : (0:ℝ)≤_) lo
    have b := hi.trans (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤8))
    calc
      _ ≤ C*(8*((v.h:ℝ)*‖EvaluationPlane.row n v.t‖)) := mul_le_mul_of_nonneg_left b C0
      _ = _ := by ring

private theorem densityPos {e z p : ℕ} (pp : 0<p) (pz : p≤z) : 0<dens e z p :=
  div_pos (SmoothRatios.positive (y:=2^e) ((one_le_div (Nat.cast_pos.mpr pp)).mpr (Nat.cast_le.mpr pz)))
    (div_pos (Nat.cast_pos.mpr (pp.trans_le pz)) (Nat.cast_pos.mpr pp))

private theorem floorFactor {X E C : ℝ} (x0 : 0<⌊X⌋₊) (e0 : 0<⌊E⌋₊)
    (c0 : 0≤C) (h : X≤C*E) : (⌊X⌋₊:ℝ)≤(2*C)*(⌊E⌋₊:ℝ) := by
  have ep : (1:ℝ)≤⌊E⌋₊ := Nat.one_le_cast.mpr e0
  have X0 : 0≤X := (Nat.cast_nonneg ⌊X⌋₊).trans (Nat.floor_le (by
    by_contra! no
    have z := Nat.floor_of_nonpos no.le
    exact x0.ne' z))
  have out : E≤2*(⌊E⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one E,ep]
  exact ((Nat.floor_le X0).trans h).trans ((mul_le_mul_of_nonneg_left out c0).trans_eq (by ring))

theorem sharpParent (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(e q p : ℕ) (θ : ℝ) (v : Site (M N) (internalWidth N e)),
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
      0<q → q≤2^e → 0<p → p≤2^e →
      let f := next N e θ
      let X := ⌊ShortScorePhysicalWidth.outer N q v.h v.b v.t⌋₊
      let E := ⌊edge N e q v.b⌋₊
      |dens f X p-dens f E p|≤(2*OriginalScalarScoreTypical.delta N)*dens f E p := by
  filter_upwards [OriginalScalarShiftTypical.shifted rh,dividedAnchors rh 0 (by norm_num),
    cutBounds,MainInternalPhysicalScale.bounds,IntegerInputScales.schedule 2,geometry]
    with N shift anchors cuts par sch geo
  intro e q p θ v elo ehi θp θhi cut qp qc pp pc f X E
  have np : 0<mainDegree N := Nat.cast_pos.mp ((mul_pos (by norm_num : (0:ℝ)<8299/10000)
    (rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _)).trans_le par.degreeLow)
  let v' := refSite v
  have info (u : Site (M N) (internalWidth N e)) := by
    let z := ShortScorePhysicalWidth.outer N q u.h u.b u.t
    have z0 : 0≤z := by dsimp only [z,ShortScorePhysicalWidth.outer];positivity
    exact anchors e q u.h u.b p θ u.t z elo ehi θp θhi cut qp qc u.pos u.high
      u.left u.right u.t0 u.t1 pp pc (by rw [rpow_zero,mul_one];exact div_le_self z0 (by norm_num)) le_rfl
  have hX := info v
  have hE := info v'
  have edgeId : ShortScorePhysicalWidth.outer N q v'.h v'.b v'.t=edge N e q v.b := rfl
  rw [edgeId] at hE
  change 0<X ∧ p≤X ∧ rootScale N≤10*index f X p ∧ index f X p≤_ ∧ _ at hX
  change 0<E ∧ p≤E ∧ rootScale N≤10*index f E p ∧ index f E p≤_ ∧ _ at hE
  have a0 : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have Ix : index f X p≤3*rootScale N := by linarith only [hX.2.2.2.1,a0]
  have Ie : index f E p≤3*rootScale N := by linarith only [hE.2.2.2.1,a0]
  have dpX := densityPos (e:=f) pp hX.2.1
  have dpE := densityPos (e:=f) pp hE.2.1
  have ax := axisCompare (q:=q) np v
  have ax₁ := floorFactor hX.1 hE.1 (Nat.cast_nonneg (mainDegree N)) ax.1
  have ax₂ := floorFactor hE.1 hX.1 (by norm_num : (0:ℝ)≤8) ax.2
  change (X:ℝ)≤(2*(mainDegree N:ℝ))*(E:ℝ) at ax₁
  change (E:ℝ)≤(2*(8:ℝ))*(X:ℝ) at ax₂
  have a0 : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have cc := cuts e θ θp cut ehi
  change (24/25:ℝ)*H N≤levelY f ∧ levelY f≤workScale N ∧ _ at cc
  have H0 : 0≤H N := mul_nonneg a0 (zero_le_one.trans geo.2.1)
  have W0 : 0≤workScale N := mul_nonneg a0 H0
  have capH : H N≤20*levelY f := by linarith only [cc.1,H0]
  have capW : levelY f≤20*workScale N := by linarith only [cc.2.1,W0]
  have root_le : rootScale N≤D N := by
    change (D N)^(1/3:ℝ)≤D N
    nth_rw 2 [←rpow_one (D N)]
    exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
  have dLe : (mainDegree N:ℝ)≤2048*D N :=
    par.degreeHigh.trans (mul_le_mul (by norm_num) root_le a0 (by norm_num))
  have L1 : 1≤L N := by linarith only [sch.2.1]
  have Lbig : log (4096*D N)≤(L N)^16 := by
    have d0 := zero_lt_one.trans_le geo.1
    have dg : log 4096≤13 := by
      rw [show (4096:ℝ)=2^12 by norm_num,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have Dlog : log (D N)≤L N := by
      exact log_le_log d0 (by change D N≤2*D N;linarith only [d0])
    have pow : (L N)^2≤(L N)^16 := pow_le_pow_right₀ L1 (by decide)
    rw [log_mul (by norm_num) d0.ne']
    nlinarith only [dg,Dlog,sch.2.1,pow,sq_nonneg (L N-1)]
  have cap (A B : ℕ) (An : 0<A) (Bn : 0<B)
      (ratio : (A:ℝ)≤(4096*D N)*(B:ℝ)) :
      log ((A:ℝ)/B)≤(L N)^16 :=
    (log_le_log (div_pos (Nat.cast_pos.mpr An) (Nat.cast_pos.mpr Bn))
      ((div_le_iff₀ (Nat.cast_pos.mpr Bn)).mpr ratio)).trans Lbig
  have capX := cap X E hX.1 hE.1
    (ax₁.trans (mul_le_mul_of_nonneg_right (by linarith only [dLe]) (Nat.cast_nonneg E)))
  have capE := cap E X hE.1 hX.1
    (ax₂.trans (mul_le_mul_of_nonneg_right (by linarith only [geo.1]) (Nat.cast_nonneg X)))
  let δ := OriginalScalarScoreTypical.delta N
  have δ0 : 0≤δ := div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (by norm_num)
  have δh : δ≤1/2 := (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    ((rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)).trans (by norm_num))
  rcases le_total X E with xe|ex
  · have law := shift f E X p hX.1 xe pp
      (hE.2.2.1.trans (by linarith only [hE.2.2.1,a0])) (by linarith only [Ie,a0]) capH capW capE dpX dpE
    exact law.trans (mul_le_mul_of_nonneg_right (by linarith only [δ0]) dpE.le)
  · have law := shift f X E p hE.1 ex pp
      (hX.2.2.1.trans (by linarith only [hX.2.2.1,a0])) (by linarith only [Ix,a0]) capH capW capX dpE dpX
    have Lb := neg_le_of_abs_le law
    rw [abs_sub_comm] at law
    have h : dens f X p≤2*dens f E p := by
      have z := mul_le_mul_of_nonneg_right δh dpX.le
      change -(δ*dens f X p)≤dens f E p-dens f X p at Lb
      linarith only [Lb,z]
    exact law.trans ((mul_le_mul_of_nonneg_left h δ0).trans_eq (by ring))

def weight (N : ℕ) (j : Fin 5) (q b : ℕ) : ℝ :=
  dens (FifthHighBoxes.nextBits N (levelBits N (route j)))
    ⌊edge N (levelBits N (route j)) q b⌋₊ 1

theorem routedOrdinary (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s q : ℕ),j.val<3 → Bands N j s →
    0<q → q≤childCeiling N j →
    ∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),∀ (t : ZMod q),
    ∀v∈sourcePoints q (rationalCutoff N) (fieldHeight N) (sourceWidth N j) (lowEdge s) Q r t,
      |MainRoutedEarlyPointPrices.pointDensity N j q Q r v-weight N j q v.2|≤
        2*OriginalScalarScoreTypical.delta N*weight N j q v.2 := by
  filter_upwards [sharpParent rh,MainRoutedMarked.nonzeroRoute,actualGuards] with N sharp internal guards
  intro j s q early band qp qY Q hQ r hr t v hv
  let e := levelBits N (route j)
  let P := lowEdge s
  let V := sourceWidth N j
  let M := fieldHeight N
  obtain ⟨elo,ehi,depend,_⟩ := internal j early
  have step : next N e (61/50)≤e := depend
  have tag := (guards j s band).tagAboveSmooth
  have near : v∈childBox q (2*P) M V Q r t := by
    have z := @MainRoutedMarked.sourceSubset q (rationalCutoff N) M V P Q r tag hQ hr t
    exact @z v hv
  have info : FifthChildAlgebra.PointData q (2*P) M V Q r t v := by
    with_reducible exact @FifthChildAlgebra.pointData q (2*P) M V Q r t hQ hr v near
  let site := AuxiliaryEnvelopeAtPoint.site info
  exact sharp e q 1 (61/50) site elo ehi (by norm_num) (by norm_num)
    step qp (qY.trans (Nat.pow_le_pow_right (by decide) depend)) (by decide) (Nat.pow_pos (by decide))

end NativeMainIncomingDenominator
