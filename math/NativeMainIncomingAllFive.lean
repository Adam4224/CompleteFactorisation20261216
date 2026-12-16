module

public import NativeMainIncomingAllFiveTail
public import NativeMainTopIncomingEnergy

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

theorem meanSquare (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (εp : 0<ε) :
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
        (count N j s q.val Q r t (f Q r) xs-c*primeBias (M N) Q)^2)/(mass*c^2)≤ε := by
  filter_upwards [NativeMainEarlyIncomingL2.normalized rh grh ε εp,NativeMainTopIncomingEnergy.normalized rh grh ε εp]
    with N early top
  intro j s n band deg rough q qY G mon irr gd A large sp f u mass c
  by_cases shape : j.val<3
  · let A' := adapt deg A mon irr gd
    let f' := OriginalMainLocalCount.fieldForm A'
    let c' := NativeMainEarlyIncomingCount.scale N j s q.val
    have e : c=c' := if_pos shape
    have heq (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) : f' Q r=f Q r :=
      checkedForm deg A mon irr gd hQ hr
    have meq : markedMean u (M N) f' (fun _ _ (_ : ZMod q.val) _=>1)=mass :=
      sameSupport u f' f _ _ heq (fun _ _ _ _ _ _=>rfl)
    have equiv : (markedMean u (M N) f' (fun Q r (t : ZMod q.val) xs=>
          (count N j s q.val Q r t (f' Q r) xs-c'*primeBias (M N) Q)^2))=
        markedMean u (M N) f (fun Q r (t : ZMod q.val) xs=>
          (count N j s q.val Q r t (f Q r) xs-c'*primeBias (M N) Q)^2) :=
      sameSupport u f' f _ _ heq (fun Q hQ r hr _ _=>by rw [heq Q hQ r hr])
    obtain ⟨p,m,h⟩ := early j s n shape band deg rough q qY A' large sp
    change (1:ℝ)/8≤markedMean u (M N) f' (fun _ _ (_ : ZMod q.val) _=>1) at m
    change markedMean u (M N) f' (fun Q r (t : ZMod q.val) xs=>
      (count N j s q.val Q r t (f' Q r) xs-c'*primeBias (M N) Q)^2)/
      (markedMean u (M N) f' (fun _ _ (_ : ZMod q.val) _=>1)*c'^2)≤ε at h
    rw [meq,equiv] at h
    rw [meq] at m
    rw [e]
    exact ⟨p,m,h⟩
  · have e : c=NativeMainTopIncomingCount.scale N q.val (lowEdge s) := if_neg shape
    rw [e]
    exact top j s n (upper shape) band deg rough q G mon irr gd A large sp

end NativeMainIncomingAllFive
