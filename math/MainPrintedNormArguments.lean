module

public import MainExecutedNormHeight

@[expose] public section

/-! Astra 6.2. Both arguments of the numerical gates at every actual
source or descendant are positive on a smooth candidate and have at most
three input lengths. The bound holds on every reachable coefficient tape. -/
noncomputable section
namespace MainPrintedNormArguments
open Filter Finset FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation FifthWindowCase
open FifthIncomingNormalization (M)
open FifthPrintedGateWiring (algebraicArgument)
open FieldIncidences (Point)
open MainExecutedNormHeight (Supported)
open MainParentChildIncidences (tapeForm)
open MainRoutedSchedule MainInternalRational
open scoped Classical Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

theorem decodeSupport {N : ℕ} (d : ℕ) {xs : List (Option ℤ)} (good : Supported N xs) :
    Supported N (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)) := by
  intro i
  by_cases h : i<d
  · have coord := FifthSourceIdealPair.listCoordinate (PhysicalFiniteSampler.decode d xs) (⟨i,h⟩ : Fin d)
    rw [show i=(⟨i,h⟩ : Fin d).val from rfl,coord]
    exact good i
  · simp [drawCoordinate,VectorCoefficientLaw.listed,List.getElem?_ofFn,h]

theorem rawPoint {V p m Q r : ℕ} (s : ZMod p) (width : V≤m) {v : Point}
    (hv : v∈FifthChildRationalPopulation.rawBox p m V Q r s) : v.1≤m ∧ v.2≤m := by
  obtain ⟨left,right⟩ := mem_product.mp (mem_filter.mp hv).1
  exact ⟨(mem_range.mp left).le.trans width,
    (mem_Ioc.mp right).2.trans ((by omega : 3*V/4≤V).trans width)⟩

theorem sources : ∀ᶠ N : ℕ in atTop,∀ {n : ℕ},n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)} (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),Supported N xs →
    ∀(j : Fin 5)(p : ℕ),∀v∈MainRoutedRaw.domain N j p Q r,
      algebraicArgument n Q r (base.form Q r) xs v≤N^3 := by
  filter_upwards [MainExecutedNormHeight.executionHeight,MainExecutedNormHeight.scales,
    MainRoutedRational.actualGuards,eventually_gt_atTop (0:ℕ)] with N coeff scales geo pos
  intro n deg b base Q hQ r hr xs supported j p v hv
  have centreIn : Bands N j (centre N j) := Finset.mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩
  have wm := (geo j (centre N j) centreIn).widthPrime
  change sourceWidth N j≤3*M N/4 at wm
  simp only [MainRoutedRaw.domain,FifthChildRationalPopulation.rawBox,Finset.mem_filter,Finset.mem_product] at hv
  have cb : sourceWidth N j≤fieldHeight N := by change sourceWidth N j≤M N;omega
  with_reducible rcases hv with ⟨⟨ha,hb⟩,_,_,_,_,_⟩
  have coord : v.1≤M N ∧ v.2≤M N := by
    refine ⟨(Finset.mem_range.mp ha).le.trans cb,(Finset.mem_Ioc.mp hb).2.trans ?_⟩
    omega
  have mn := MainExecutedRationalGate.heightLe pos
  have degLe : n+2+1≤N := by have := scales.2.2.1;omega
  exact MainInternalChildLoop.normHeight _ _ degLe (deg ▸ MainExecutedNormHeight.heightPow N)
    coord.1 coord.2 (coeff deg base Q hQ r hr xs supported)

theorem internal : ∀ᶠ N : ℕ in atTop,∀ {n : ℕ},n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)} (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),Supported N xs →
    ∀e : ℕ,baseBits N≤e → e≤firstBits N → ∀k : MainInternalRecursiveExecution.Key N,
    ∀v∈MainInternalRecursiveExecution.domain N Q r e k,
      FieldIncidences.norm (tapeForm Q r (base.form Q r) xs) v/k.1.val≤N^3 := by
  filter_upwards [MainExecutedNormHeight.executionHeight,MainExecutedNormHeight.scales,
    FifthChildSchedule.liveRange,eventually_gt_atTop (0:ℕ)] with N coeff scales geo pos
  intro n deg b base Q hQ r hr xs supported e lo hi k v hv
  have width := (widthRange lo hi).2
  have cm : childV N≤3*M N/4 := geo.2.2.2.2
  simp only [MainInternalRecursiveExecution.domain,FifthChildRationalPopulation.rawBox,Finset.mem_filter,Finset.mem_product] at hv
  have cb : internalWidth N e≤M N := by omega
  with_reducible rcases hv with ⟨⟨ha,hb⟩,_,_,_,_,_⟩
  have coord : v.1≤M N ∧ v.2≤M N := by
    refine ⟨(Finset.mem_range.mp ha).le.trans cb,(Finset.mem_Ioc.mp hb).2.trans ?_⟩
    omega
  have mn := MainExecutedRationalGate.heightLe pos
  have degLe : n+2+1≤N := by have := scales.2.2.1;omega
  refine (Nat.div_le_self _ _).trans (MainInternalChildLoop.normHeight _ _ degLe
    (deg ▸ MainExecutedNormHeight.heightPow N) coord.1 coord.2 ?_)
  exact coeff deg base Q hQ r hr _ (decodeSupport (n+2) supported)

end MainPrintedNormArguments
#print axioms MainPrintedNormArguments.sources
#print axioms MainPrintedNormArguments.internal
