module

public import FifthActiveRational
public import FifthChildWideCount

@[expose] public section

/-! Astra 6.2. All active first-child primes on the actual original law. -/
noncomputable section
namespace FifthActiveChildLaw
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open FifthChildFieldCount FifthChildRationalPopulation FifthActiveRational
open FifthOwnRationalPopulation (workScale)
open FifthSourcePairCase (fixed)
open scoped Topology BigOperators Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

theorem countCofactor {n q y M V Q r : ℕ} [Fact q.Prime]
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) {s : ZMod q}
    (N : ℕ) (f : FieldIncidences.Form (n+2)) (a : Fin (n+2)→ℤ)
    (root : a∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s) :
    let P := childBox q y M V Q r s
    let F := sampledForm Q r f (VectorCoefficientLaw.listed a)
    count N n q Q r f P a=(P.filter (fun v => SmoothIntervals.smooth (cutoff N) (FieldIncidences.norm F v/q))).card := by
  intro P F
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  unfold count
  apply sum_congr rfl
  intro v hv
  have data : PointData q y M V Q r s v := @pointData q y M V Q r s hQ hr v hv
  have root' : FieldIncidences.isRoot F q s.val := root
  have divisible := (FieldIncidences.rootAtSlope F v (FifthChildAnyModulus.denominatorUnit data)).mpr
    ((FifthChildAnyModulus.pointSlope data).symm ▸ root')
  have divis : (q:ℤ)∣FieldIncidences.evaluation F v := Int.ofNat_dvd_left.mpr divisible
  have cofactor : (dividedValue q Q r f v a).natAbs=FieldIncidences.norm F v/q := Int.natAbs_ediv_of_dvd divis
  unfold pointCount ScalarPopulations.ordinary
  rw [cofactor]
  split <;> simp_all

/-- The actual rational and algebraic ordinary gates on the active interval.
The chosen grid witness is shared by its exception bound and the count law. -/
theorem originalOwnLaw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∃ G : ℝ,0≤G ∧ ∀ᶠ N : ℕ in atTop,∀ q : Active N,
      0<envSize (Height N) ∧
      (by letI : Fact q.val.Prime := ⟨(activeData q).1⟩
          exact badProbability q.val (Cutoff N) (Height N) (Width N)≤exp (-workScale N/2000000)) ∧
      (by letI : Fact q.val.Prime := ⟨(activeData q).1⟩
          exact FifthChildRationalGrid.markedMean q.val (Height N)
            (fun Q r s => if FifthChildRationalGrid.gridBad G N q.val Q r s then 1 else 0)≤exp (-workScale N/4000000)) ∧
      ∀ (n Q r : ℕ) (c e : ℕ→ℤ),n+2=mainDegree N → Q∈fieldPrimes (Height N) → r∈offsets (Height N) →
      (∀p : ℕ,p.Prime → p≤Cutoff N → ¬p∣N) →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀j,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤e j ∧ e j≤1) →
      let f := fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 → ∀s : ZMod q.val,admissible q.val Q r s →
      ¬IsDeficient N q.val Q r s → ¬FifthChildRationalGrid.gridBad G N q.val Q r s →
      let P := childBox q.val (Cutoff N) (ShortScorePhysicalWidth.fieldM N) (childV N) Q r s
      let D₀ := reference N q.val Q r P
      let μ := FifthChildRootLaw.conditionalMean N n Q r q.val f s (count N n q.val Q r f P)
      0<D₀ ∧ (7/8)*D₀≤μ ∧ μ≤(9/8)*D₀ ∧
      (7/16)*m N q.val*exp (-(2048*H N))≤μ ∧
      FifthChildRootLaw.conditionalMean N n Q r q.val f s
        (fun a => if count N n q.val Q r f P a<μ/2 ∨ 3*μ/2<count N n q.val Q r f P a then 1 else 0)≤
        exp (-(60*ShortDescent.rate N)) := by
  obtain ⟨G,G0,grid⟩ := activeSlopeLaw rh grh
  refine ⟨G,G0,?_⟩
  filter_upwards [activeRationalLaw rh grh,grid,FifthChildAnyModulus.activeTwoSided rh grh C Cp]
    with N rational slopes tape
  intro q
  obtain ⟨prime,live,qTop⟩ := activeData q
  letI : Fact q.val.Prime := ⟨prime⟩
  obtain ⟨env,floor,bad,card⟩ := rational q
  obtain ⟨gridBad,near,_⟩ := slopes q
  refine ⟨env,bad,gridBad,?_⟩
  intro n Q r c e degree hQ hr rough anchor digits bits f fAnchor binary monic fDegree s hs good gridGood
  have hh : Height N=ShortScorePhysicalWidth.fieldM N := rfl
  have raw := (card Q hQ r hr s hs good).1
  rw [hh] at raw
  with_reducible exact (tape q.val n Q r c e degree live qTop hQ hr rough anchor digits bits
    fAnchor binary monic fDegree s hs floor raw (near Q hQ r hr s hs gridGood))

end FifthActiveChildLaw
#print axioms FifthActiveChildLaw.countCofactor
#print axioms FifthActiveChildLaw.originalOwnLaw
