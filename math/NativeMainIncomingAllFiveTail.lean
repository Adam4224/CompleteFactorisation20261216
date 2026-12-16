module

public import NativeMainIncomingUnifiedData
public import NativeMainEarlyIncomingTight
public import NativeMainTopIncomingTight

@[expose] public section

/-! Astra 6.2. Both required original-law estimates for the same complete
observed incoming count in every printed main route. -/
noncomputable section
namespace NativeMainIncomingAllFive
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthIncomingNormalization
open FifthIncomingAllPrimes (Incoming incomingData)
open NativeWeightedPooledCentre (primeBias)
open NativeMainIncomingUnifiedData (scale adapt checkedForm sameSupport upper)
open NativeMainEarlyIncomingCount (count)
open NativeRoutedNarrow (fail)
open FifthIncomingPublic (markedMean originalSampler)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 16000000
set_option maxRecDepth 22000

local instance {N : ℕ} (q : Incoming N) : NeZero q.val :=
  ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩

def C : ℝ := max NativeMainEarlyIncomingTight.C NativeMainTopIncomingTight.C

theorem priced (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),Bands N j s → n+2=mainDegree N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀q : Incoming N,q.val≤childCeiling N j → ∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 →
      ∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let f := A.form
      let u := originalSampler N large sp
      let mass := markedMean u (M N) f (fun _ _ (_ : ZMod q.val) _=>1)
      let c := scale N j s q.val
      0<c ∧ (1:ℝ)/8≤mass ∧
      markedMean u (M N) f (fun Q r (t : ZMod q.val) xs=>
        fail c (count N j s q.val Q r t (f Q r) xs-c*primeBias (M N) Q))≤C*(D N)^(-7*B N) := by
  filter_upwards [NativeMainEarlyIncomingTight.original rh grh,NativeMainTopIncomingTight.original rh grh,
    NativeRoutedMarkMass.lower rh grh,IntegerInputScales.geometry]
    with N early top massBound geo
  intro j s n band deg rough q qY G mon irr gd A large sp f u mass c
  have massLo : (1:ℝ)/8≤mass := massBound n deg q f large sp
  have eta0 : 0≤(D N)^(-7*B N) := rpow_nonneg (zero_le_one.trans geo.1) _
  by_cases shape : j.val<3
  · let A' := adapt deg A mon irr gd
    let f' := OriginalMainLocalCount.fieldForm A'
    let c' := NativeMainEarlyIncomingCount.scale N j s q.val
    have e : c=c' := if_pos shape
    have heq (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) : f' Q r=f Q r :=
      checkedForm deg A mon irr gd hQ hr
    have equiv : (markedMean u (M N) f' (fun Q r (t : ZMod q.val) xs=>
          fail c' (count N j s q.val Q r t (f' Q r) xs-c'*primeBias (M N) Q)))=
        markedMean u (M N) f (fun Q r (t : ZMod q.val) xs=>
          fail c' (count N j s q.val Q r t (f Q r) xs-c'*primeBias (M N) Q)) :=
      sameSupport u f' f _ _ heq (fun Q hQ r hr _ _=>by rw [heq Q hQ r hr])
    obtain ⟨p,h⟩ := early j s n shape band deg rough q qY A' large sp
    change 0<c' at p
    change markedMean u (M N) f' (fun Q r (t : ZMod q.val) xs=>
      fail c' (count N j s q.val Q r t (f' Q r) xs-c'*primeBias (M N) Q))≤_ at h
    rw [equiv] at h
    rw [e]
    refine ⟨p,massLo,h.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) eta0
  · have e : c=NativeMainTopIncomingCount.scale N q.val (lowEdge s) := if_neg shape
    obtain ⟨p,h⟩ := top j s n (upper shape) band deg rough q G mon irr gd A large sp
    rw [e]
    refine ⟨p,massLo,h.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) eta0

theorem strongTail (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),Bands N j s → n+2=mainDegree N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀q : Incoming N,q.val≤childCeiling N j → ∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 →
      ∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let f := A.form
      let u := originalSampler N large sp
      let mass := markedMean u (M N) f (fun _ _ (_ : ZMod q.val) _=>1)
      let c := scale N j s q.val
      0<c ∧ (1:ℝ)/8≤mass ∧
      markedMean u (M N) f (fun Q r (t : ZMod q.val) xs=>
        fail c (count N j s q.val Q r t (f Q r) xs-c*primeBias (M N) Q))/mass≤(D N)^(-6*B N) := by
  filter_upwards [priced rh grh,NativeRoutedNarrow.normalizedPrice C] with N raw normalize
  intro j s n band deg rough q qY G mon irr gd A large sp f u mass c
  obtain ⟨cp,ml,h⟩:=raw j s n band deg rough q qY G mon irr gd A large sp
  exact ⟨cp,ml,normalize _ _ ml h⟩
end NativeMainIncomingAllFive
