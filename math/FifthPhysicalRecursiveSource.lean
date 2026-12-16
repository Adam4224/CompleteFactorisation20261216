module

public import FifthRecursiveSourceSearch
public import MainPhysicalPrivateQuota

@[expose] public section

/-! Astra 6.2. A fifth source reached from an actually represented private
norm uses the uniquely determined physical centered field. -/
noncomputable section
namespace FifthPhysicalRecursiveSource
open Filter Finset Real FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthIncomingPublic FifthOwnRationalPopulation MainRoutedSchedule PrivateWindowPopulations
open PrivateWindowMinimum MainActualRecursiveTree MainTopRecursiveInterface
open FifthRecursiveSourceSearch FifthRecursiveSourceExecution FifthPrintedStoppedSource MainInternalDepthFirst
open MainParentChildIncidences (tapeForm)
open MainRoutedRational (lowEdge)
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 8400000
universe u

def physicalBase (N n : ℕ) (height : 4≤M N) (odd : Odd N)
    (b : Polynomial (ZMod 2)) (irr : Irreducible b) (degree : b.natDegree=n+2) :
    FifthIncomingPublic.BaseFamily N n (M N) b :=
  Classical.choice (centeredFamily N n (M N) height odd b irr degree)

theorem agreesWithPhysicalBase {N n Q r : ℕ} (height : 32≤M N) (odd : Odd N)
    (b : Polynomial (ZMod 2)) (irr : Irreducible b) (degree : b.natDegree=n+2)
    (other : FifthIncomingPublic.BaseFamily N n (M N) b)
    (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N)) :
    (physicalBase N n ((by decide : 4≤32).trans height) odd b irr degree).form Q r=other.form Q r :=
  CenteredFieldUniqueness.baseAgreement _ _ height hQ hr

private theorem octaveEnd {s : ℕ} (sp : 0<s) : 2*2^(s-1)=2^s := by
  rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega : 1≤s)]

private theorem actualBand {N : ℕ} {i : Bin N} {p : ℕ} {mask : PrivateWindowPopulations.Mask N}
    (pos : 0<expn i) (inBand : p∈usable mask i) : p∈Ioc (2^(expn i-1)) (2^expn i) := by
  have bound := (sourcePrimeData (mem_filter.mp inBand).1).2
  exact mem_Ioc.mpr ⟨bound.1,(octaveEnd pos) ▸ bound.2⟩

private theorem bandUnique {p s t : ℕ} (hs : p∈Ioc (2^(s-1)) (2^s)) (ht : p∈Ioc (2^(t-1)) (2^t)) : s=t := by
  by_contra different
  rcases lt_or_gt_of_ne different with h|h
  · exact (not_le_of_gt (mem_Ioc.mp ht).1 ((mem_Ioc.mp hs).2.trans
      (Nat.pow_le_pow_right (by decide) (by omega : s≤t-1)))).elim
  · exact (not_le_of_gt (mem_Ioc.mp hs).1 ((mem_Ioc.mp ht).2.trans
      (Nat.pow_le_pow_right (by decide) (by omega : t≤s-1)))).elim

/-- Every reached fifth-window prime in a represented norm really came
from its unique usable octave in the original physical field. -/
theorem suppliedPrime : ∀ᶠ N : ℕ in atTop, ∀ n (A : OriginalMainLocalCount.BaseFamily N n)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) (xs : List (Option ℤ)) (z : KalaiClassLaw.Reduced N),
    z∈represented (MainFivePrivateClasses.mask A f Q r xs) →
    ∀p : ℕ,printedWindow N p → p∣z.a →
    ∃ i : Bin N, i.1=4 ∧ p∈usable (MainFivePrivateClasses.mask A f Q r xs) i ∧
      ¬MainTopRecursiveClean.fails (failedTree A N.size.size (firstBits N)) N n p Q r f xs := by
  filter_upwards [PrivateWindowPopulations.ranges] with N bands
  intro n A f Q r xs z supplied p win divides
  let mask := MainFivePrivateClasses.mask A f Q r xs
  obtain ⟨x,product⟩ := (mem_filter.mp supplied).2
  rw [product] at divides
  obtain ⟨q,hq,pq⟩ := (win.1.prime.dvd_finsetProd_iff id).mp divides
  obtain ⟨i,_,inChoice⟩ := mem_biUnion.mp hq
  have qu : q∈usable mask i := (mem_powersetCard.mp (x.2 i).property).1 inChoice
  have prime := (sourcePrimeData (mem_filter.mp qu).1).1
  have eq : p=q := ((Nat.dvd_prime prime).mp pq).resolve_left win.1.ne_one
  have pu : p∈usable mask i := eq.symm ▸ qu
  obtain ⟨_,s,band,inside⟩ := (fifthTag N p).mpr win
  let j : Bin N := ⟨4,s,band⟩
  have matchBand : expn i=expn j := bandUnique (actualBand (bands.1 i) pu) inside
  have first : i.1=4 := congrArg Sigma.fst (bands.2 matchBand)
  have good := (mem_filter.mp pu).2.2.1
  have maskEq : mask i p=MainTopRecursiveClean.fails (failedTree A N.size.size (firstBits N)) N n p Q r f xs := by
    have large : ¬i.1.val<3 := by rw [first]; decide
    simp only [mask,MainFivePrivateClasses.mask,if_neg large]
  exact ⟨i,first,pu,fun fail=>good (maskEq ▸ fail)⟩

/-- A represented private norm supplies at least one fifth prime. -/
theorem someSupplied : ∀ᶠ N : ℕ in atTop, ∀ (mask : PrivateWindowPopulations.Mask N)
    (z : KalaiClassLaw.Reduced N),z∈represented mask →
    ∃(p : ℕ) (i : Bin N),i.1=4 ∧ printedWindow N p ∧ p∣z.a ∧ p∈usable mask i := by
  filter_upwards [PrivateWindowPopulations.ranges] with N bands
  intro mask z repr
  obtain ⟨x,norm⟩ := (mem_filter.mp repr).2
  let j : Fin 5 := 4
  let mid : Bin N := ⟨j,centre N j,mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩⟩
  have count : 0<MainRoutedSchedule.count N j := by
    by_contra! zero
    have z := Nat.eq_zero_of_le_zero zero
    have none : centre N j=0 := by simp [centre,z]
    have center : 0<centre N j := bands.1 mid
    omega
  have mass := (x.1.property j).1
  have existsBin : ∃ i : Bin N,i.1=j ∧ 0<(x.1.val i).val := by
    by_contra! no
    have z : (∑ i∈univ.filter (fun i : Bin N=>i.1=j), (x.1.val i).val)=0 := by
      apply sum_eq_zero
      intro i hi
      exact Nat.eq_zero_of_le_zero (no i (mem_filter.mp hi).2)
    omega
  obtain ⟨i,ij,ipos⟩ := existsBin
  obtain ⟨sub,card⟩ := mem_powersetCard.mp (x.2 i).property
  obtain ⟨p,hp⟩ := card_pos.mp (card.symm ▸ ipos)
  have hu := sub hp
  have pp := (sourcePrimeData (mem_filter.mp hu).1).1
  have inside := actualBand (bands.1 i) hu
  have tag : Tagged N j p := ⟨pp,expn i,(by simpa only [ij] using! i.2.property),inside⟩
  have pprod : p∈primes x := mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  exact ⟨p,i,ij,(fifthTag N p).mp tag,norm.symm ▸ dvd_prod_of_mem id pprod,hu⟩

/-- The checked search is invoked at an actual fifth prime dividing the
released norm of the original private supply. Its source and child gate
bounds are the only procedural hypotheses of the stopped estimate. -/
theorem onePhysicalSource (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ) (deg : n+2=mainDegree N) (height : 4≤M N) (odd : Odd N),
    0<N → ¬N.Prime → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2)) (monic : b.Monic) (irr : Irreducible b) (bd : b.natDegree=n+2),
    let base := physicalBase N n height odd b irr bd
    let A := asInternal deg monic irr bd base
    ∀ (Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀ (xs : List (Option ℤ)),xs.length=n+2 →
    ∀ (z : KalaiClassLaw.Reduced N),z∈represented (MainFivePrivateClasses.mask A base.form Q r xs) →
    ∀ p : ℕ,printedWindow N p → p∣z.a →
    let f := OriginalMainLocalCount.fieldForm A Q r
    ∀ {H GR GA : Type u} [Fintype GR] [Fintype GA] [Nonempty GR] [Nonempty GA]
      (S : SourceRecognizers N n p Q r f xs H GR GA)
      (R : MainInternalRecursiveExecution.Recognizers N n Q r (tapeForm Q r f xs) H GR GA)
      (fieldBad : ℤ) (initial : H), SourceBounds S → MainInternalRecursiveExecution.GateBounds R →
    let ts := tapes (blocks (MainRoutedRaw.domain N 4 p Q r) (GR×(GA×SourceTape N Q r GR GA)))
      (FifthPrintedRawQuota.rawCap reserve N)
    budgetScale N * CommonField.mass ts (fun bits=>CommonField.flag
      ((FifthRecursiveSourceExecution.run S R fieldBad reserve bits initial).2.failedFlag))≤ts.length := by
  filter_upwards [suppliedPrime,atFifth rh grh reserve positive] with N supply search
  intro n deg height odd pos comp rough b monic irr bd base A Q r hQ hr xs len z rz p win divides f
    H GR GA fGR fGA nonGR nonGA S R fieldBad initial sg rg
  obtain ⟨_,_,_,good⟩ := supply n A base.form Q r xs z rz p win divides
  exact search n deg pos comp rough rough b monic irr bd base p Q r win hQ hr xs len good S R fieldBad initial sg rg
end FifthPhysicalRecursiveSource
#print axioms FifthPhysicalRecursiveSource.agreesWithPhysicalBase
#print axioms FifthPhysicalRecursiveSource.suppliedPrime
#print axioms FifthPhysicalRecursiveSource.someSupplied

#print axioms FifthPhysicalRecursiveSource.onePhysicalSource
