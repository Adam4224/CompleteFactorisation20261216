module

public import NativeLateMainOwnDensityFloor
public import NativeLateMainOwnMean
public import NativeLateMainFixedProxy
public import NativeLateMainFixedTapeComparison
public import FiniteUnmarkedMixture

@[expose] public section

/-! Astra 6.2. The fixed-tag third-tail at its true unmarked mean.
The proxy prices separately include exhaustion of the original word. -/
noncomputable section
namespace NativeLateMainOwnTailAtFibre
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Tagged)
open FifthIncomingNormalization (M)
open NativeLateMainSchedule (sigma)
open NativeLateMainRootTape (sigmaPos)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (observed potential centre densitySum proxySum remainder countTape)
open NativeLateMainFixedTapeComparison (complete)
open NativeLateMainOwnMean (coefficients)
open NativeLateMainOwnRare (rationalReference)
open OriginalMainProxyConcentration (error)
open NativeMainEarlyIncomingProxy (fails)
open FifthIncomingPublic (BaseFamily)
open OriginalFieldLaw FiniteExpectation
open scoped Classical BigOperators Topology
set_option maxHeartbeats 11200000
set_option maxRecDepth 24000
set_option linter.hashCommand false

def residualPrice : ℝ := 8192*4^2

def loss (n : ℕ) (xs : List (Option ℤ)) : ℝ := if complete n xs then 0 else 1

theorem exhausted {k : ℕ} :
    ∀ᶠ N : ℕ in atTop,∀n,n+2=mainDegree N → ∀ (large : 64≤N.size),
      (coefficients k N n large).mean (loss n)≤(D N)^(-7*B N) := by
  filter_upwards [OriginalSignedRootTape.precisionRate 0 le_rfl,FifthOwnSeparated.coefficientPrices,
    IntegerInputScales.geometry] with N precision sizes geo
  intro n deg large
  let σ := sigma k N
  have sp : 0<σ := sigmaPos k large
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  have dn : n+2≤N.size := by
    rw [deg]
    exact (by omega : mainDegree N≤8*mainDegree N).trans sizes.2.1
  have read : (coefficients k N n large).mean (loss n)=
      1-FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun _=>1) :=
    NativeLateMainFixedTapeComparison.exhausted sp jp
  rw [read]
  have ex := FifthOwnFieldCount.exhaustionBound σ N.size (n+2) large sp dn
  have p := precision 1 (by decide) (Nat.pow_pos (by decide)) 1 (by simp)
  simp only [Nat.cast_one,mul_one,one_mul,one_pow] at p
  have b0 : 0≤B N := by unfold B; positivity
  exact ex.trans (((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤16) (exp_pos _).le).trans p).trans
    (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [b0])))

private theorem relativeSmall : ∀ᶠ N : ℕ in atTop,
    3*(error N)^2+(D N)^(-7*B N)≤(1/64:ℝ)^2 := by
  filter_upwards [NativeRoutedRelativeEnergy.common,
    NativeRoutedRelativeEnergy.small 4 ((1/64:ℝ)^2) (by norm_num),geometry] with N near h geo
  have e : (error N)^2=(D N)^(-(1/2:ℝ)) := by
    unfold error
    rw [←rpow_natCast,←rpow_mul (zero_le_one.trans geo.1)]
    norm_num
  rw [e]
  linarith only [near.1,h]

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀(i : Fin 5) (p n : ℕ),Tagged N i p → n+2=mainDegree N →
      ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂)
        (large : 64≤N.size) (Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) → IsUnit (Q:ZMod N) →
      rationalReference k N i p/2≤((rationalPoints k N i p Q r).card:ℝ) →
    let f := base.form Q r
    let P := coefficients k N n large
    let Z := observed (N:=N) k i p Q r f
    let T := DyadicSearchLaw.completed (remainder k N i p Q r f)
    let c := centre k N i p
    P.prob (fun xs=>FiniteRealizedTail.failure (1/3) (P.mean Z) (Z xs))≤
      4*(D N)^(-7*B N)+residualPrice*P.mean (fun xs=>(T xs/c)^2) := by
  filter_upwards [NativeLateMainFixedProxy.localMoments late rh grh,NativeLateMainOwnDensityFloor.actual late rh,
    exhausted (k:=k),relativeSmall] with N proxy centreFloor exhaust small
  intro nz i p n tag deg B₂ base large Q r hQ hr qu enough f P Z T c
  let S := densitySum k N i p Q r
  let X := proxySum k N i p Q r f
  let U := DyadicSearchLaw.completed X
  let η := (D N)^(-7*B N)
  obtain ⟨positive,Sfloor⟩ := centreFloor i p tag
  have cp : 0<c := positive
  have cS : c/4≤S := Sfloor Q hQ r hr enough
  have Sp : 0<S := (div_pos cp (by norm_num)).trans_le cS
  have raw := proxy i p tag n deg base Q hQ r hr
  have ex : P.mean (loss n)≤η := exhaust n deg large
  have read (G : (Fin (n+2)→ℤ)→ℝ) :
      P.mean (DyadicSearchLaw.completed G)=FifthOwnFieldCount.finiteMean (sigma k N) N.size (n+2) G :=
    OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
  have decomp (xs : List (Option ℤ)) : Z xs=U xs+T xs := by
    dsimp only [Z]
    rw [observed,if_pos qu,countTape]
    dsimp only [U,T,DyadicSearchLaw.completed]
    by_cases done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
    · simp only [if_pos done,X]
    · simp only [if_neg done,zero_add]
  have event (xs : List (Option ℤ)) : (if S/64< |U xs-S| then (1:ℝ) else 0)=
      DyadicSearchLaw.completed (fun x=>fails S (X x)) xs+loss n xs := by
    by_cases hx : complete n xs
    · simp only [loss,if_pos hx,add_zero,U,DyadicSearchLaw.completed,if_pos (show xs=
        VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) from hx),fails]
    · have h : ¬xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := hx
      have v : S/64< |-S| := by rw [abs_neg,abs_of_pos Sp];linarith only [Sp]
      simp only [loss,if_neg hx,U,DyadicSearchLaw.completed,if_neg h,zero_sub,if_pos v,zero_add]
  have proxyTail : P.prob (fun xs=>S/64< |U xs-S|)≤4*η := by
    change P.mean (fun xs=>if S/64< |U xs-S| then 1 else 0)≤_
    simp_rw [event]
    rw [P.mean_add,read]
    linarith only [raw.1,ex]
  have squareEq (xs : List (Option ℤ)) : (U xs-S)^2=
      DyadicSearchLaw.completed (fun x=>(X x-S)^2) xs+S^2*loss n xs := by
    by_cases hx : complete n xs
    · simp only [loss,if_pos hx,mul_zero,add_zero,U,DyadicSearchLaw.completed,if_pos (show xs=
        VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) from hx)]
    · have h : ¬xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := hx
      simp only [loss,if_neg hx,U,DyadicSearchLaw.completed,if_neg h,zero_sub,neg_sq,mul_one,zero_add]
  have proxySq : P.mean (fun xs=>(U xs-S)^2)≤(3*(error N)^2+η)*S^2 := by
    simp_rw [squareEq]
    rw [P.mean_add,read,P.mean_scale]
    have ex' := mul_le_mul_of_nonneg_left ex (sq_nonneg S)
    linarith only [raw.2,ex']
  have first : P.mean (fun xs=>|U xs/S-1|)≤1/64 := by
    let W := fun xs=>|U xs/S-1|
    have n0 : 0≤P.mean W := P.mean_nonneg (fun _ _=>abs_nonneg _)
    have j := P.jensen 2 W (fun _ _=>abs_nonneg _)
    have scale (xs : List (Option ℤ)) : (W xs)^2=(1/S^2)*(U xs-S)^2 := by
      dsimp only [W]
      rw [sq_abs]
      field_simp [Sp.ne']
    simp_rw [scale] at j
    rw [P.mean_scale] at j
    have e := mul_le_mul_of_nonneg_left proxySq (div_nonneg zero_le_one (sq_nonneg S))
    have eq : (1/S^2)*((3*(error N)^2+η)*S^2)=3*(error N)^2+η := by field_simp [Sp.ne']
    rw [eq] at e
    exact ((le_sqrt n0 (sq_nonneg (1/64:ℝ))).mpr (j.trans (e.trans small))).trans_eq (sqrt_sq (by norm_num))
  have res (xs : List (Option ℤ)) : (T xs/S)^2≤4^2*(T xs/c)^2 := by
    have a := div_le_div_of_nonneg_left (abs_nonneg (T xs)) (div_pos cp (by norm_num)) cS
    have shear : |T xs|/(c/4)=4*(|T xs|/c) := by ring
    rw [shear] at a
    have b := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) Sp.le) a 2
    have es : (|T xs|/S)^2=(T xs/S)^2 := by rw [div_pow,div_pow,sq_abs]
    have ec : (|T xs|/c)^2=(T xs/c)^2 := by rw [div_pow,div_pow,sq_abs]
    rw [es,mul_pow,ec] at b
    exact b
  have rP := P.mono (fun xs _=>res xs)
  rw [P.mean_scale] at rP
  apply (FiniteRealizedTail.centered P Z U T Sp decomp first).trans
  apply add_le_add proxyTail
  unfold residualPrice
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left rP (by norm_num)

end NativeLateMainOwnTailAtFibre
set_option linter.hashCommand false in
#print axioms NativeLateMainOwnTailAtFibre.exhausted
set_option linter.hashCommand false in
#print axioms NativeLateMainOwnTailAtFibre.actual
