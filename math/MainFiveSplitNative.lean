module

public import MainFiveSplit
public import MainRoutedEarlyClean

@[expose] public section

/-! Astra 6.2. All five original source windows supply private split primes
with numerically ordinary tags and recursive clean candidates on one field. -/
noncomputable section
namespace MainFiveSplitNative
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization MainRoutedSchedule FifthIncomingAllPrimes FifthOwnRationalPopulation
open MainRoutedRational (lowEdge)
open MainActualRecursiveMass MainActualRecursiveTree MainTopRecursiveInterface
open FifthCleanOctaves (onField fieldMono)
open scoped Classical BigOperators Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

def earlyMask {N n : ℕ} (A : OriginalMainLocalCount.BaseFamily N n) : MainFiveSplit.Early :=
  fun j Q r xs p=>MainRoutedEarlyClean.fails N n j p Q r (OriginalMainLocalCount.fieldForm A Q r)
    (failedTree A N.size.size (MainRoutedEarlyTree.childStep N j)) xs

theorem allWindows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,(deg : n+2=mainDegree N) → Odd N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (mo : F.Monic) (ir : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A:=asInternal deg mo ir fd base
      let bad:=failedTree A N.size.size (firstBits N)
      let u:=originalSampler N large sp
      onField u N n (fun Q r xs=>if MainFiveSplit.short N (earlyMask A) bad base.form Q r xs then 1 else 0)
        ≤(D N)^(-2*B N)+1/16 := by
  filter_upwards [MainFiveSplit.combined rh grh,MainRoutedEarlyClean.simultaneous rh grh,
    MainRoutedTopNormalization.bandTags] with N all early tags
  intro n deg odd rough F mo ir fd base large sp A _bad _u
  apply all n deg odd rough F mo ir fd base large sp (earlyMask A) (MainRoutedEarlyClean.scarce A)
    ((D N)^(-2*B N)) _ (early n deg rough A large sp)
  intro Q _ r _ xs good j s ej band
  let P:=lowEdge s
  have uPos : 0<((sourcePrimes P).card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr (tags j s band).1)
  have few : MainRoutedEarlyClean.fraction N n j P Q r (OriginalMainLocalCount.fieldForm A Q r)
      (failedTree A N.size.size (MainRoutedEarlyTree.childStep N j)) xs≤1/4 := le_of_not_gt (fun v=>
    good ⟨⟨j,s⟩,MainRoutedEarlyClean.bandsMem.mpr ⟨ej,band⟩,v⟩)
  unfold MainRoutedEarlyClean.fraction at few
  have b:=(div_le_iff₀ uPos).mp few
  unfold earlyMask
  linarith only [b]
end MainFiveSplitNative
#print axioms MainFiveSplitNative.allWindows
