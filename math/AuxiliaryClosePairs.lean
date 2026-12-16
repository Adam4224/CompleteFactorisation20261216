module

public import AuxiliaryGridMoment
public import FifthOwnThinGrid

@[expose] public section

/-! Astra 6.2. Actual ordered nearly parallel pairs in the twenty
auxiliary rational populations, averaged on the original finite tape. -/
noncomputable section
namespace AuxiliaryClosePairs
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryTaggedPopulation
open AuxiliaryTaggedEnergy AuxiliaryTaggedGrid AuxiliaryOriginalMoment RationalGridEnergy
open AuxiliaryTaggedPoints (points)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

theorem subset {q p y M V Q r : ℕ} (s : ZMod q) :
    AuxiliaryTaggedPoints.points q p y M V Q r s⊆FifthOwnRationalPopulation.points y M V p Q r := by
  intro v hv
  obtain ⟨a,x,h,_⟩ := mem_filter.mp hv
  obtain ⟨left,right⟩ := mem_product.mp a
  have b := mem_of_mem_erase (mem_of_mem_erase right)
  obtain ⟨range,smooth,_⟩ := mem_filter.mp x
  exact mem_filter.mpr ⟨mem_product.mpr ⟨left,b⟩,mem_filter.mpr ⟨range,smooth,by simp⟩,h,Subsingleton.elim _ _⟩

theorem exactCell {q p y j M V Q r i k : ℕ} (s : ZMod q) :
    GridPointCounts.population (AuxiliaryTaggedPoints.points q p y M V Q r s)
      (FifthOwnThinGrid.label j M V p Q r) (k,i)=AuxiliaryGridMoment.cellSize q p y j M V Q i k (r,s) := by
  unfold GridPointCounts.population AuxiliaryGridMoment.cellSize
  congr 2
  ext v
  simp only [AuxiliaryTaggedPoints.points,RationalPointInverse.raw,cell,mem_filter,mem_product,
    FifthOwnThinGrid.label,Prod.mk.injEq]
  tauto

def count (N q p y M V Q : ℕ) (t : ℕ×ZMod q) : ℝ :=
  (FifthOwnFieldCount.closePairs N (AuxiliaryTaggedPoints.points q p y M V Q t.1 t.2)).card

theorem physical {N q p y M V Q : ℕ} (pp : 0<p) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q)
    (hr : t.1∈offsets M) (vp : 0<V) (jp : 0<mesh N) :
    count N q p y M V Q t≤13*(mesh N:ℝ)*∑i∈range (mesh N),∑k∈range (mesh N),
      (AuxiliaryGridMoment.cellSize q p y (mesh N) M V Q i k t)^2 := by
  rcases t with ⟨r,s⟩
  have h := FifthOwnThinGrid.subsetCount (N:=N) pp hQ hr vp jp _ (subset (p:=p) (y:=y) s)
  simpa only [exactCell,count,FifthChildRationalGrid.meshEq] using h

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {r : Row} (row : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests r N q p →
    let M := height d N
    let V := alphabet d (value r.width) N
    let y := alphabet mainD a N
    avg q M (count N q p y M V)≤13*(2*(1048577:ℝ)^2+2)*(ref r N q p)^2/(mesh N:ℝ) := by
  filter_upwards [AuxiliaryGridMoment.actual rh grh row,meshRanges] with N cells meshInfo
  intro q p inst pp pc cond req M V y
  let j := mesh N
  have jp : 0<j := (by decide : 0<2).trans_le meshInfo.1
  have jr : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  let F := fun Q t=>∑i∈range j,∑k∈range j,(AuxiliaryGridMoment.cellSize q p y j M V Q i k t)^2
  have a := avgMono (q:=q) (M:=M) (f:=count N q p y M V) (g:=fun Q t=>13*(j:ℝ)*F Q t)
    (fun Q hQ t ht=>physical pp hQ t (mem_product.mp (mem_filter.mp ht).1).1 (Nat.pow_pos (by decide)) jp)
  rw [avgScale] at a
  apply a.trans ((mul_le_mul_of_nonneg_left (cells q p pp pc cond req)
    (show (0:ℝ)≤13*(j:ℝ) by positivity)).trans_eq ?_)
  change 13*(j:ℝ)*((2*(1048577:ℝ)^2+2)*(ref r N q p)^2/(j:ℝ)^2)=_
  change _=13*(2*(1048577:ℝ)^2+2)*(ref r N q p)^2/(j:ℝ)
  field_simp [jr.ne'] <;> ring

theorem rootMarked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {r : Row} (row : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [Fact q.Prime],0<p → p.Coprime q → alphabet mainD a N≤q →
    requests r N q p → ∀(large : 64≤N.size) (n : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
    let M := height d N
    let V := alphabet d (value r.width) N
    let y := alphabet mainD a N
    let u := AuxiliaryActualRootLaw.sampler N large
    FifthIncomingPublic.markedMean u M f (fun Q t s _=>count N q p y M V Q (t,s))≤
      78*(2*(1048577:ℝ)^2+2)*(ref r N q p)^2/(mesh N:ℝ) := by
  filter_upwards [actual rh grh row,requestCaps row,AuxiliaryActualRootLaw.guards] with N law caps guard
  intro q p inst pp pc yq req large n f M V y u
  have cond : q=1 ∨ q.Prime ∧ alphabet mainD a N≤q := Or.inr ⟨inst.out,yq⟩
  have g := guard q yq (caps q p inst.out.pos pp req).2.1
  have b := law q p pp pc cond req
  change avg q M (count N q p y M V)≤13*(2*(1048577:ℝ)^2+2)*(ref r N q p)^2/(mesh N:ℝ) at b
  rw [AuxiliaryActualRootLaw.avgEq] at b
  have z := MainInternalMarked.weighted u M f g.1 g.2.1 g.2.2
    (fun Q t s=>count N q p y M V Q (t,s)) (fun _ _ _ _ _ _=>Nat.cast_nonneg _)
  apply z.trans ((mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤6)).trans_eq ?_)
  ring

end AuxiliaryClosePairs
#print axioms AuxiliaryClosePairs.rootMarked
#print axioms AuxiliaryClosePairs.actual
