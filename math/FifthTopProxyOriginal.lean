module

public import FifthTopScalarSquare
public import FifthTopObservables
import all FifthOwnFieldCount

@[expose] public section

/-! Astra 6.2. The all-fibre scalar proxy square on the original rational
draw of either top window, using its actual tagged rational point set. -/
noncomputable section
namespace FifthTopProxyOriginal

open Filter Finset Real FifthWindowCase FifthIncoming FifthOwnRationalPopulation FifthOwnFieldCount
open FifthSourcePairCase FifthIncomingPublic MainRoutedSchedule IntegerInputScales
open private densityNonneg from FifthOwnFieldCount
open scoped Classical Topology BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000


theorem original (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N →
    ∀{F : Polynomial (ZMod 2)} (base : BaseFamily N n (fieldHeight N) F),
    ∀(j : Fin 5) (p : ℕ),route j=0 → Tagged N j p →
    let m := actualReference N p
    let d := FifthOwnGlobalMoment.commonDensity N
    originalMean (fieldHeight N) (fun Q r =>
      DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
        (fun xs=>(summedProxy N n j p Q r (base.form Q r) xs-siteMass N n j p Q r)^2))≤ε*(m*d)^2 := by
  filter_upwards [FifthTopScalarSquare.ownL2 rh (ε/40) (by positivity),MainRoutedTopOwn.topGeometry,
    MainRoutedTopOwn.topTagCap,fifthSourceOriginalLaw rh,FifthSourcePositiveRows.ownDensityNear rh]
    with N scalar geometry tags rational near
  intro n degree F base j p top inWindow m d
  have hEq : ShortScorePhysicalWidth.fieldM N=fieldHeight N := rfl
  rw [hEq] at scalar near
  have vp : p.Prime := inWindow.1
  have mark : p∈sourcePrimes (p-1) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have h:=vp.two_le;omega,by have h:=vp.two_le;omega⟩,vp⟩
  obtain ⟨_population,_many,_rare,whole,_exception,_grid⟩ := rational p vp (tags j p inWindow)
  have points (Q r : ℕ) : MainRoutedRaw.rationalPoints N j p Q r=
      ownPoints (rationalCutoff N) (fieldHeight N) (parentV N) p Q r := by
    rw [MainRoutedRaw.rationalPoints,(geometry j top).1]
    exact FifthOwnSource.samePoints vp.pos
  let H := fun Q r => siteMass N n j p Q r
  let A : ℕ→ℕ→ℝ := fun Q r => DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
    (fun xs=>(summedProxy N n j p Q r (base.form Q r) xs-H Q r)^2)
  have phase (Q : ℕ) (hQ : Q∈fieldPrimes (fieldHeight N)) (r : ℕ) (hr : r∈offsets (fieldHeight N)) :
      A Q r≤(ε/40)*(H Q r)^2 := by
    have v := base.valid Q hQ r hr
    with_reducible
      simpa only [A,H,siteMass,summedProxy,points,BaseFamily.form] using
        scalar n Q r (p-1) p (rationalCutoff N) (base.c Q r) (base.e Q r) degree hQ hr mark v.1 v.2.1 v.2.2.1
  have size (Q : ℕ) (hQ : Q∈fieldPrimes (fieldHeight N)) (r : ℕ) (hr : r∈offsets (fieldHeight N)) :
      (H Q r)^2≤4*d^2*((actualPoints N p Q r).card:ℝ)^2 := by
    dsimp only [H,siteMass]
    rw [points]
    let S := ownPoints (rationalCutoff N) (fieldHeight N) (parentV N) p Q r
    have h (v : ℕ×ℕ) (hv : v∈S) : 0<d ∧ d≤density N n Q r v ∧ density N n Q r v≤2*d := by
      with_reducible
        simpa only [d,FifthOwnGlobalMoment.commonDensity,density] using near n (p-1) p Q r (rationalCutoff N) degree hQ hr mark v hv
    have nonneg : 0≤referenceMass N n Q r S := sum_nonneg (s:=S) (fun v _=>densityNonneg N n Q r v)
    have up : referenceMass N n Q r S≤2*d*(S.card:ℝ) := calc
      _ ≤ ∑ _v∈S,2*d := by
        unfold referenceMass
        exact sum_le_sum (s:=S) (fun v hv => (h v hv).2.2)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
    have eq : actualPoints N p Q r=S := FifthOwnSource.samePoints vp.pos
    rw [eq]
    exact (pow_le_pow_left₀ nonneg up 2).trans_eq (by ring)
  have h1 := originalMono (fieldHeight N) A (fun Q r=>(ε/40)*(H Q r)^2) phase
  have h2 := originalMono (fieldHeight N) (fun Q r=>(H Q r)^2)
    (fun Q r=>(4*d^2)*((actualPoints N p Q r).card:ℝ)^2) size
  rw [originalScale] at h1 h2
  calc
    _ ≤ (ε/40)*originalMean (fieldHeight N) (fun Q r=>(H Q r)^2) := h1
    _ ≤ (ε/40)*((4*d^2)*originalMean (fieldHeight N) (fun Q r=>((actualPoints N p Q r).card:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (ε/40)*((4*d^2)*(10*m^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left whole (by positivity)) (by positivity)
    _ = _ := by ring

end FifthTopProxyOriginal
#print axioms FifthTopProxyOriginal.original
