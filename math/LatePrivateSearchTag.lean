module

public import LatePrivateSourceCoverage
public import PrivateFactorSearchLoop
public import MainPrivateWindowReciprocal

@[expose] public section

/-! Astra 6.2. The literal deterministic window address of each prime
in a represented norm has the good-source and numerical properties
of the original bin that supplied that prime. -/
noncomputable section
namespace LatePrivateSearchTag

open Filter Finset FifthWindowCase FifthIncoming
open MainRoutedSchedule (Bands Tagged)
open MainRoutedRational (lowEdge)
open NativeLateMainJointLaw (Tape)
open LateMainSourceFirstStep (Child)
open LateMainSourceCleanPoint (Bad fails)
open MainPrivateWindowReciprocal (tagPrimes mem_tagPrimes)
open PrivateWindowPopulations (Bin expn)
open PrivateWindowMinimum (represented)
open PrivateFactorSearchLoop (slot slotTagged)
open LatePrivateSourceCoverage (mask)
open KalaiClassLaw (Reduced)
open scoped Topology Classical

theorem actual :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀{k n : ℕ}
    (retained : Bool) (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : ∀i : Fin 5,Bad (fun q : Child k N i=>q.val)) (z : Tape)
    {a : Reduced N},a∈represented (mask retained large f bad z) →
    ∀{p : ℕ},p.Prime → p∣a.a →
      Tagged N (slot N p) p ∧ ¬NumericalPrimeBands.bad p ∧
      ¬fails (fun q : Child k N (slot N p)=>q.val) (bad (slot N p)) retained
        k (slot N p) p z.1.1 z.1.2 large (f z.1.1 z.1.2) z.2 := by
  filter_upwards [MainPrivateWindowReciprocal.eventual_windows,MainRoutedSchedule.windowBounds,
    MainRoutedTopNormalization.bandTags] with N separate range tags
  intro nz k n retained large f bad z a ha p pp dvd
  obtain ⟨i,hi,clean,num⟩:=LatePrivateSourceCoverage.factorTag retained large f bad z ha pp dvd
  have bi : Bands N i.1 (expn i) := i.2.property
  have T : Tagged N i.1 p := ((tags i.1 (expn i) bi).2 p hi).1
  have A : Tagged N (slot N p) p := slotTagged ⟨i.1,T⟩
  have mem {j : Fin 5} (hj : Tagged N j p) : p∈tagPrimes N j :=
    mem_tagPrimes.mpr ⟨MainPrivateScreenRepresented.bound_cutoff (fun j s h=>(range j s h).2) hj,hj⟩
  have e : slot N p=i.1 := by
    by_contra ne
    exact (Finset.disjoint_left.mp (separate.2.1 _ _ ne)) (mem A) (mem T)
  exact ⟨A,num,by rw [e];exact clean⟩

end LatePrivateSearchTag
set_option linter.hashCommand false in
#print axioms LatePrivateSearchTag.actual
