module

public import LateMainSourceFirstStep
public import LateMainSourceCleanPoint
public import LatePrivateCutoffs
public import LateInternalGeometry

@[expose] public section

/-! Astra 6.2. The exact prime obtained from a verified late main source
norm is present in the actual child pool and has its physical affine mark. -/
noncomputable section
namespace LateMainSourceChildAddress
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open MainRoutedSchedule (Bands route)
open MainRoutedRational (lowEdge)
open MainPrivateGenusLimit (Rough)
open NativeLateMainSchedule (baseBits levelBits nextBits childCeiling sourceWidth actualGuards)
open NativeLateMainIncoming (pool incomingData)
open LateMainSourceFirstStep (Child children address bound)
open LateMainSourceCleanPoint (Bad clean)
open LateMainSourceIncidence (lostPoints)
open FifthSourceIncidence (pointSlope)
open scoped Classical Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def bad {k N : ℕ} {i : Fin 5} (tree : Bad (fun q : Child k N i=>q.val)) :
    Bad (fun q : Child k N i=>q.val) :=
  fun q Q r t xs=>NumericalPrimeBands.bad q.val ∨ tree q Q r t xs

theorem all {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (q : ℕ),
    q∈children k N i ↔ q.Prime ∧ LatePrivateCutoffs.base k N<q ∧ q≤childCeiling k N i := by
  filter_upwards [LateInternalGeometry.reserveReady late] with N ready
  have lower (ell : ℕ) : baseBits k N≤levelBits k N ell := by
    cases ell with
    | zero => exact ready.2.2.2.1.le.trans ready.2.2.2.2.1
    | succ ell => exact le_max_left _ _
  have down (ell : ℕ) : levelBits k N (ell+1)≤levelBits k N ell :=
    (NativeLateMainSchedule.stepDrop late ready.1 (lower ell) ready.2.1).2.1
  have seq : Antitone (levelBits k N) := antitone_nat_of_succ_le down
  have cap (i : Fin 5) : childCeiling k N i≤2^levelBits k N 1 :=
    Nat.pow_le_pow_right (by decide) (seq (Nat.le_add_left 1 (route i)))
  intro i q
  have e : LatePrivateCutoffs.base k N=2^baseBits k N := by
    rw [LatePrivateCutoffs.base_eq,NativeLateMainSchedule.terminal]
  refine ⟨?_,?_⟩
  · intro m
    let z : Child k N i := ⟨q,m⟩
    exact ⟨(incomingData (address z)).1,e.symm ▸ (incomingData (address z)).2.1,bound z⟩
  · rintro ⟨pr,lo,hi⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨e ▸ lo,hi.trans (cap i)⟩,pr⟩,hi⟩

theorem site {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s : ℕ),Bands N i s → Rough N →
    ∀(Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) → ∀(n p : ℕ),p∈sourcePrimes (lowEdge s) →
    ∀(f : FieldIncidences.Form (n+2)),FieldIncidences.evaluation f (r,Q)=(N:ℤ) →
    ∀xs : List (Option ℤ),xs.length=n+2 →
    ∀ tree : Bad (fun q : Child k N i=>q.val),∀v∈clean (fun q : Child k N i=>q.val) tree k N n i p Q r f xs,
    ∀q : Child k N i,q.val∣FieldIncidences.norm (sampledForm Q r f xs) v →
      marked Q r f (pointSlope q.val v) xs ∧ ¬tree q Q r (pointSlope q.val v) xs := by
  filter_upwards [actualGuards late,PhysicalLateMainAssembly.tagRange late] with N guards tags
  intro i s band rough Q r hQ hr n p hp f anchor xs len tree v hv q dv
  let P:=lowEdge s
  have g:=guards i s band
  have pp : P≤2*P := by omega
  have qQ : q.val<Q := ((bound q).trans_lt g.childAboveTag).trans_le
    (pp.trans (g.upperTag.trans (fieldPrimeData hQ).2.1.le))
  have qV : q.val≤sourceWidth k N i/2 := (bound q).trans g.childUnderWidth
  have qN : ¬q.val∣N := rough q.val (incomingData (address q)).1
    (((bound q).trans g.childAboveTag.le).trans (pp.trans (tags i s band)))
  obtain ⟨point,save⟩:=mem_sdiff.mp hv
  have transfer := @LateMainSourceIncidenceSite.chargedPoint k N n p q.val P Q r (inferInstance) i hp hQ hr qQ qV qN
    f anchor xs len v point dv
  have good : ¬tree q Q r (pointSlope q.val v) xs := by
    intro miss
    apply save
    let pred := fun w : ℕ×ℕ => ∃ j : Child k N i,
      j.val∣FieldIncidences.norm (sampledForm Q r f xs) w ∧ tree j Q r (pointSlope j.val w) xs
    change v∈@Finset.filter _ pred (fun w=>Classical.propDecidable (pred w))
      (NativeLateMainFixedCount.ordinary k N i p Q r f xs)
    exact (@Finset.mem_filter _ pred (fun w=>Classical.propDecidable (pred w)) _ _).mpr ⟨point,q,dv,miss⟩
  exact ⟨transfer.1,good⟩

end LateMainSourceChildAddress
set_option linter.hashCommand false in
#print axioms LateMainSourceChildAddress.all
set_option linter.hashCommand false in
#print axioms LateMainSourceChildAddress.site
