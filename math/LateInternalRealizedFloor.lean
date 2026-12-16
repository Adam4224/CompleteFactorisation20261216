module

public import LateInternalLowerScalar
public import LateInternalSufficient
public import LateInternalCountError
public import NativeLateMainFibre

@[expose] public section

/-! Astra 6.2. Every actual internal site has positive completed finite mean
on its own admissible root fibre, with sharp exponent .966 for rare fibres. -/
noncomputable section
namespace LateInternalRealizedFloor
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming
open LateInternalGeometry LateInternalProfile
open LateInternalReferenceBudget (scale K)
open LateInternalSiteProjection (sumAt)
open LateInternalCountError (hits potential observed)
open NativeLateMainFibre (original decoded wordOnSupport)
open FifthChildAlgebra (pointData)
open FifthIncomingPublic (BaseFamily)
open OriginalMainCalibration (Mode)
open PhysicalPointTest (Request test)
open OriginalSignedRootTape (finiteMass)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open OriginalFieldLaw FiniteExpectation
open scoped Topology Classical BigOperators
set_option maxHeartbeats 12500000
set_option maxRecDepth 23000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def siteTest {q n : ℕ} (k N e : ℕ) (o : Request (cut k N e))
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (_s : ZMod q) (v : ℕ×ℕ) (xs : List (Option ℤ)) : ℝ :=
  (test o).read (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs))

theorem range {q n : ℕ} (k N e : ℕ) (o : Request (cut k N e))
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :
    0≤observed k N e o f Q r s xs ∧
      observed k N e o f Q r s xs≤((childBox q (y N) (M N) (width k N e) Q r s).card:ℝ) := by
  unfold observed potential
  split
  · split
    · exact ⟨le_rfl,Nat.cast_nonneg _⟩
    · unfold hits
      have ub := sum_le_sum (s:=childBox q (y N) (M N) (width k N e) Q r s)
        (fun v _=>((test o).unit (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs))).2)
      simp only [sum_const,nsmul_eq_mul,mul_one] at ub
      exact ⟨sum_nonneg (fun v _=>((test o).unit _).1),ub⟩
  · exact ⟨le_rfl,Nat.cast_nonneg _⟩

theorem selected (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k)
    (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N → ∀q : Incoming k N,q.val≤2^e₀ N →
      ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,
      (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀base : BaseFamily N n (M N) B₂,∀(large : 64≤N.size) (Q r : ℕ),Q∈fieldPrimes (M N) →
      r∈offsets (M N) → IsUnit (Q:ZMod N) → ∀s : ZMod q.val,admissible q.val Q r s →
    let e := e₀ N
    let f := base.form Q r
    let P := original k N Q r large f s
    let Z := observed k N e o.ask f Q r s
    let S := childBox q.val (y N) (M N) (width k N e) Q r s
    let m := childReference q.val (y N) (M N) (width k N e)
    let c := scale k N e q.val o.ask
    let d := LateInternalProxyMoment.density k N q.val Q r o.ask
    (∀v∈S,exp (-(966/1000:ℝ)*H N)≤d v ∧
      lowerConstant*d v≤P.mean (siteTest k N e o.ask f Q r s v)) ∧
    lowerConstant*sumAt k N e Q r s o.ask≤P.mean Z ∧
    lowerConstant*exp (-(966/1000:ℝ)*H N)*(S.card:ℝ)≤P.mean Z ∧
    (m/2≤(S.card:ℝ) → lowerConstant*(c/(8*K^2))≤P.mean Z) := by
  filter_upwards [LateInternalLowerScalar.actual rh grh late e₀ fit ω ω0,
    NativeLateMainRootTape.finite late,LateInternalSufficient.selected rh grh late e₀ fit ω ω0]
    with N scalar root enough
  intro n deg q qc o rough B₂ irr mon bd base large Q r hQ hr unit s hs e f P Z S m c d
  have mass : 0<finiteMass N.size (sigma k N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr (incomingData q).1.pos))).trans_le
      (root n deg q large Q r f s hs (fun _=>0) (by simp)).1
  have each (v : ℕ×ℕ) (hv : v∈S) : exp (-(966/1000:ℝ)*H N)≤d v ∧
      lowerConstant*d v≤P.mean (siteTest k N e o.ask f Q r s v) := by
    let G := fun x=>(test o.ask).read (FifthChildPointCase.value q.val Q r f v x)
    have low := scalar n q.val (y N) Q r deg (Or.inr ⟨q,rfl⟩) qc rough hQ hr B₂ mon irr bd base o s
      (Or.inr hs) v (pointData s hQ hr hv)
    change _ ∧ lowerConstant*d v≤P.mean (fun xs=>G (PhysicalFiniteSampler.decode (n+2) xs))
    rw [decoded large f s mass G]
    simpa only [PhysicalLateMainLaw.finite,if_neg (incomingData q).1.ne_one] using! low
  have sum : lowerConstant*sumAt k N e Q r s o.ask≤P.mean Z := by
    change lowerConstant*(∑v∈S,d v)≤P.mean Z
    rw [mul_sum]
    have cap := sum_le_sum (s:=S) (fun v hv=>(each v hv).2)
    have eq : P.mean Z=∑v∈S,P.mean (siteTest k N e o.ask f Q r s v) := by
      rw [←P.mean_sum]
      apply P.congr
      intro xs hx
      obtain ⟨_,mark⟩ := wordOnSupport large f s hs mass hx
      change observed k N e o.ask f Q r s xs=_
      rw [observed,if_pos unit,potential,if_neg mark.2.1,hits]
      rfl
    exact cap.trans_eq eq.symm
  have countBound : lowerConstant*exp (-(966/1000:ℝ)*H N)*(S.card:ℝ)≤
      lowerConstant*sumAt k N e Q r s o.ask := by
    have z := sum_le_sum (s:=S) (fun v hv=>(each v hv).1)
    simp only [sum_const,nsmul_eq_mul] at z
    exact (by ring : lowerConstant*exp (-(966/1000:ℝ)*H N)*(S.card:ℝ)=
        lowerConstant*((S.card:ℝ)*exp (-(966/1000:ℝ)*H N))).le.trans
      (mul_le_mul_of_nonneg_left z lowerConstant_pos.le)
  refine ⟨each,sum,countBound.trans sum,fun enoughCount=>?_⟩
  exact (mul_le_mul_of_nonneg_left ((enough q qc o Q r hQ hr s).2 enoughCount) lowerConstant_pos.le).trans sum
end LateInternalRealizedFloor
set_option linter.hashCommand false in
#print axioms LateInternalRealizedFloor.range
set_option linter.hashCommand false in
#print axioms LateInternalRealizedFloor.selected
