module

public import FifthExecutedPhysicalSource
public import MainRoutedEarlyClean

@[expose] public section

/-! Astra 6.2. Read the clean-point mark for every required divisor on
the field and at the exact level selected by each of the five sources. -/
noncomputable section
namespace RoutedExecutedChildren
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainRoutedSchedule MainActualRecursiveTree MainTopRecursiveSearch
open OriginalMainLocalCount (fieldForm)
open MainRoutedEarlyTree (childStep)
open MainParentChildIncidences (tapeForm)
open FieldIncidences (Point)
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5800000
set_option maxRecDepth 16000

abbrev start (N : ℕ) (j : Fin 5) := levelBits N (route j+1)

def points {N n : ℕ} (A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ) (xs : List (Option ℤ)) :=
  if j.val<3 then MainRoutedEarlyClean.cleanPoints N n j p Q r (fieldForm A Q r) (failedTree A N.size.size (start N j)) xs
  else cleaned (failedTree A N.size.size (firstBits N)) N n p Q r (fieldForm A) xs

def passes {N n : ℕ} (A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ) (xs : List (Option ℤ)) :=
  if j.val<3 then ¬MainRoutedEarlyClean.fails N n j p Q r (fieldForm A Q r) (failedTree A N.size.size (start N j)) xs
  else ¬MainTopRecursiveClean.fails (failedTree A N.size.size (firstBits N)) N n p Q r (fieldForm A) xs

theorem topRoute (j : Fin 5) (h : ¬j.val<3) : route j=0 := by
  fin_cases j <;> norm_num at h <;> norm_num [route,Matrix.cons_val_succ]

theorem levels : ∀ᶠ N : ℕ in atTop,∀j : Fin 5,baseBits N≤start N j ∧ start N j≤firstBits N ∧ firstBits N≤topBits N := by
  filter_upwards [MainRoutedMarked.rootCeilings,MainRoutedMarked.initialStep,MainRoutedMarked.earlyDecreases]
    with N cut init dec
  intro j
  have u := cut j
  change 2^start N j≤2^firstBits N at u
  have lo : baseBits N≤start N j := le_max_left _ _
  exact ⟨lo,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp u,init ▸ dec 0 (by decide)⟩

theorem taggedOctave {N p : ℕ} {j : Fin 5} (tag : Tagged N j p) :
    ∃s,Bands N j s ∧ p∈sourcePrimes (2^(s-1)) := by
  obtain ⟨pr,s,band,inside⟩ := tag
  obtain ⟨lo,hi⟩ := mem_Ioc.mp inside
  cases s with
  | zero => simp at lo hi;omega
  | succ s =>
    refine ⟨s+1,band,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,?_⟩,pr⟩⟩
    simpa only [Nat.succ_sub_one,Nat.pow_succ,Nat.mul_comm] using hi

theorem ordinary : ∀ᶠ N : ℕ in atTop,∀ {n : ℕ}(A : OriginalMainLocalCount.BaseFamily N n)
    (j : Fin 5)(p Q r : ℕ)(xs : List (Option ℤ)),
    points A j p Q r xs⊆MainRoutedRaw.ordinaryPoints N n j p Q r (fieldForm A Q r) xs := by
  filter_upwards [MainRoutedTopOwn.topGeometry] with N geo
  intro n A j p Q r xs
  by_cases early : j.val<3
  · rw [points,if_pos early]
    exact sdiff_subset
  · obtain ⟨wid,cut⟩:=geo j (topRoute j early)
    rw [points,if_neg early]
    simpa only [MainRoutedRaw.ordinaryPoints,MainRoutedRaw.rationalPoints,wid,cut,FifthOwnRawSearch.smoothPoints,
      FifthOwnRationalPopulation.actualPoints] using! (sdiff_subset (s:=FifthOwnRawSearch.smoothPoints N n p Q r (fieldForm A Q r) xs) :
      cleaned (failedTree A N.size.size (firstBits N)) N n p Q r (fieldForm A) xs ⊆ _)

theorem usable : ∀ᶠ N : ℕ in atTop,∀ {n : ℕ}(A : OriginalMainLocalCount.BaseFamily N n)
    (j : Fin 5)(p Q r : ℕ)(xs : List (Option ℤ)),Tagged N j p → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    xs.length=n+2 → (∀l : ℕ,l.Prime → l≤2^topBits N → ¬l∣N) →
    FieldIncidences.evaluation (fieldForm A Q r) (r,Q)=(N:ℤ) →
    ∀v∈points A j p Q r xs,∀q : ℕ,q.Prime → 2^baseBits N<q → q≤2^start N j →
    q∣FieldIncidences.norm (sampledForm Q r (fieldForm A Q r) xs) v →
    marked Q r (fieldForm A Q r) (FifthSourceIncidence.pointSlope q v) xs ∧
    ¬failedTree A N.size.size (start N j) q Q r (FifthSourceIncidence.pointSlope q v) xs := by
  filter_upwards [levels,ordinary,MainRoutedRational.actualGuards,MainRoutedTopOwn.topGeometry] with N lv sub geo top
  intro n A j p Q r xs tag hQ hr len rough anchor v hv q pr above cap div
  obtain ⟨s,band,hp⟩ := taggedOctave tag
  have guards:=geo j s band
  have qv : q≤sourceWidth N j/2 := cap.trans guards.childUnderWidth
  have below := qv.trans ((Nat.div_le_self _ _).trans guards.widthPrime)
  have qQ := below.trans_lt (fieldPrimeData hQ).2.1
  have nq := rough q pr (cap.trans (Nat.pow_le_pow_right (by decide) ((lv j).2.1.trans (lv j).2.2)))
  letI : Fact q.Prime := ⟨pr⟩
  have own := sub A j p Q r xs hv
  refine ⟨(MainRoutedEarlyIncidence.chargedPoint j hp hQ hr qQ qv nq (fieldForm A Q r) anchor len own div).1,?_⟩
  by_cases early : j.val<3
  · rw [points,if_pos early] at hv
    have kept := (mem_sdiff.mp hv).2
    intro bad
    apply kept
    let label : MainRoutedEarlyTree.Child N j := ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,cap⟩,pr⟩⟩
    simp only [MainRoutedEarlyIncidence.lostPoints,mem_filter]
    exact ⟨own,label,div,bad⟩
  · rw [points,if_neg early] at hv
    have eq := (top j (topRoute j early)).2
    have lev : start N j=firstBits N := by
      change 2^start N j=2^firstBits N at eq
      exact (Nat.pow_right_injective (by decide : 2≤2)) eq
    rw [lev] at cap ⊢
    let label : FifthIncomingAllPrimes.Incoming N := ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,cap⟩,pr⟩⟩
    intro bad
    apply (mem_sdiff.mp hv).2
    simp only [FifthSourceIncidence.lostPoints,mem_filter]
    exact ⟨(mem_sdiff.mp hv).1,label,div,bad⟩

end RoutedExecutedChildren
#print axioms RoutedExecutedChildren.usable
