module

public import RoutedExecutedPrices
public import RoutedExecutedDescendants

@[expose] public section

/-! Astra 6.2. Exact rank prices and all reciprocal child marks for the
same represented norm and the same physical source and internal form. -/
noncomputable section
namespace RoutedPhysicalInputs
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainRoutedSchedule MainActualRecursiveTree MainTopRecursiveInterface
open FifthPrintedStoppedSource (algebraicInverse rawInverse)
open FifthOwnRawSearch (rankSpace)
open PrivateWindowPopulations PrivateWindowMinimum
open RoutedExecutedChildren (passes start)
open OriginalMainLocalCount (fieldForm)
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

structure Prices {N n : ℕ}(A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ)
    (xs : List (Option ℤ)) (reserve : ℚ) : Prop where
  done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  below : p<Q
  clean : RoutedExecutedChildren.points A j p Q r xs⊆MainRoutedRaw.ordinaryPoints N n j p Q r (fieldForm A Q r) xs
  rational : MainRoutedRaw.rationalPoints N j p Q r⊆MainRoutedRaw.domain N j p Q r
  ordinary : MainRoutedRaw.ordinaryPoints N n j p Q r (fieldForm A Q r) xs⊆MainRoutedRaw.rationalPoints N j p Q r
  algebraic : (MainRoutedRaw.rationalPoints N j p Q r).card≤4*algebraicInverse reserve N*(RoutedExecutedChildren.points A j p Q r xs).card
  candidates : (MainRoutedRaw.ordinaryPoints N n j p Q r (fieldForm A Q r) xs).card≤16*(RoutedExecutedChildren.points A j p Q r xs).card
  raw : rankSpace (MainRoutedRaw.domain N j p Q r).card≤256*rawInverse reserve N*(RoutedExecutedChildren.points A j p Q r xs).card

theorem prices (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (reserve : ℚ) (pos : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ}(deg : n+2=mainDegree N), (∀l : ℕ,l.Prime → l≤2^topBits N → ¬l∣N) →
    ∀(b : Polynomial (ZMod 2))(monic : b.Monic)(irr : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    let A:=asInternal deg monic irr bd base
    ∀(j : Fin 5)(p Q r : ℕ),Tagged N j p → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀xs : List (Option ℤ),passes A j p Q r xs → Prices A j p Q r xs reserve := by
  filter_upwards [RoutedExecutedPrices.topPrices rh grh reserve pos,RoutedExecutedPrices.earlyPrices rh grh reserve pos]
    with N top early
  intro n deg rough b mo ir bd base A j p Q r tag hQ hr xs pass
  by_cases e : j.val<3
  · have startEq : start N j = MainRoutedEarlyTree.childStep N j := rfl
    have g := early n deg rough A j p Q r e tag hQ hr xs (by simpa only [passes,if_pos e,startEq] using pass)
    obtain ⟨done,below,clean,rat,ord,alg,can,raw⟩:=g
    exact ⟨done,below,by simpa only [RoutedExecutedChildren.points,if_pos e,startEq] using clean,rat,ord,
      by simpa only [RoutedExecutedChildren.points,if_pos e,startEq] using alg,
      by simpa only [RoutedExecutedChildren.points,if_pos e,startEq] using can,
      by simpa only [RoutedExecutedChildren.points,if_pos e,startEq] using raw⟩
  · have fieldEq : fieldForm A Q r=base.form Q r := OriginalMainLocalCount.fieldForm_at A hQ hr
    have good : ¬MainTopRecursiveClean.fails (failedTree A N.size.size (firstBits N)) N n p Q r base.form xs := by
      simpa only [passes,if_neg e,MainTopRecursiveClean.fails,MainTopRecursiveClean.cleanCount,fieldEq] using pass
    have g := top n deg rough b mo ir bd base j p Q r (RoutedExecutedChildren.topRoute j e) tag hQ hr _ xs good
    obtain ⟨done,below,clean,rat,ord,alg,can,raw⟩:=g
    have eq : RoutedExecutedChildren.points A j p Q r xs=
        MainTopRecursiveSearch.cleaned (failedTree A N.size.size (firstBits N)) N n p Q r base.form xs := by
      simp only [RoutedExecutedChildren.points,if_neg e,MainTopRecursiveSearch.cleaned,fieldEq]
    exact ⟨done,below,by simpa only [eq,fieldEq] using clean,rat,by simpa only [fieldEq] using ord,
      by simpa only [eq] using alg,by simpa only [eq,fieldEq] using can,by simpa only [eq] using raw⟩

private theorem bandUnique {p s t : ℕ} (hs : p∈Ioc (2^(s-1)) (2^s)) (ht : p∈Ioc (2^(t-1)) (2^t)) : s=t := by
  by_contra different
  rcases lt_or_gt_of_ne different with h|h
  · exact (not_le_of_gt (mem_Ioc.mp ht).1 ((mem_Ioc.mp hs).2.trans (Nat.pow_le_pow_right (by decide) (by omega : s≤t-1)))).elim
  · exact (not_le_of_gt (mem_Ioc.mp hs).1 ((mem_Ioc.mp ht).2.trans (Nat.pow_le_pow_right (by decide) (by omega : t≤s-1)))).elim

theorem supplied : ∀ᶠ N : ℕ in atTop, ∀ n (A : OriginalMainLocalCount.BaseFamily N n)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) (xs : List (Option ℤ)) (z : KalaiClassLaw.Reduced N),
    fieldForm A Q r=f Q r → z∈represented (MainFivePrivateClasses.mask A f Q r xs) →
    ∀(j : Fin 5)(p : ℕ),Tagged N j p → p∣z.a → passes A j p Q r xs := by
  filter_upwards [PrivateWindowPopulations.ranges] with N bands
  intro n A f Q r xs z eqF repr j p tag divides
  let mask:=MainFivePrivateClasses.mask A f Q r xs
  obtain ⟨x,product⟩:=(mem_filter.mp repr).2
  rw [product] at divides
  obtain ⟨q,hq,pq⟩:=(tag.1.prime.dvd_finsetProd_iff id).mp divides
  obtain ⟨i,_,picked⟩:=mem_biUnion.mp hq
  have qu : q∈usable mask i := (mem_powersetCard.mp (x.2 i).property).1 picked
  have prime:=(sourcePrimeData (mem_filter.mp qu).1).1
  have eq : p=q := ((Nat.dvd_prime prime).mp pq).resolve_left tag.1.ne_one
  have pu : p∈usable mask i := eq.symm ▸ qu
  obtain ⟨_,s,band,inside⟩:=tag
  let key : Bin N:=⟨j,s,band⟩
  have interval := (sourcePrimeData (mem_filter.mp pu).1).2
  have endEq : 2*2^(expn i-1)=2^expn i := by rw [mul_comm,←pow_succ,Nat.sub_add_cancel (bands.1 i)]
  have same : expn i=expn key := bandUnique (mem_Ioc.mpr ⟨interval.1,endEq ▸ interval.2⟩) inside
  have which : i.1=j := congrArg Sigma.fst (bands.2 same)
  have good := (mem_filter.mp pu).2.2.1
  by_cases e : j.val<3
  · simpa only [passes,mask,MainFivePrivateClasses.mask,which,if_pos e,MainFiveSplitNative.earlyMask,
      MainRoutedEarlyTree.childStep,start,levelBits] using good
  · simpa only [passes,mask,MainFivePrivateClasses.mask,which,if_neg e,MainTopRecursiveClean.fails,
      MainTopRecursiveClean.cleanCount,eqF] using good

end RoutedPhysicalInputs
#print axioms RoutedPhysicalInputs.prices
#print axioms RoutedPhysicalInputs.supplied
