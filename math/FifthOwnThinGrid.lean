module

public import FifthOwnFieldCount
public import FifthOwnRationalPopulation
public import ActualThinPairs

@[expose] public section

/-! Astra 6.2. Count nearly parallel pairs of the prescribed fifth source on
the same rational grid on which the character second moment is measured. -/
noncomputable section
namespace FifthOwnThinGrid
open Finset Real FifthIncoming FifthOwnRationalPopulation RootGridPairs GridPointCounts
open scoped BigOperators Classical

def coefficients (v : ℕ×ℕ) : ℤ×ℤ := (v.1,v.2)
def label (j M V p Q r : ℕ) (v : ℕ×ℕ) : Cell :=
  (denominatorBin j V v.2,numeratorBin j M V p (PhysicalRationalHistogram.numerator Q r p v))

private theorem box {y M V p Q r : ℕ} (pp : 0<p) (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) {v : ℕ×ℕ} (mem : v∈points y M V p Q r) :
    ActualThinPairs.Bounds r Q M V (coefficients v) ∧
    ActualThinPairs.height r Q (coefficients v)=p*(PhysicalRationalHistogram.numerator Q r p v:ℝ) := by
  obtain ⟨_,ab,_,sl,bn,_⟩ := physical pp hQ hr mem
  obtain ⟨_,num,eq,_⟩ := mem_filter.mp mem
  let k := PhysicalRationalHistogram.numerator Q r p v
  change Q*v.1+p*k=r*v.2 at eq
  have er : (Q:ℝ)*v.1+(p:ℝ)*k=(r:ℝ)*v.2 := by exact_mod_cast eq
  have id : ActualThinPairs.height r Q (coefficients v)=(p:ℝ)*k := by
    simp only [ActualThinPairs.height,coefficients,Int.cast_natCast]
    linarith only [er]
  have range := tagData pp num
  have lb : (M:ℝ)*V≤16*((p:ℝ)*k) := by exact_mod_cast range.2.1
  have ub : 8*((p:ℝ)*k)≤(M:ℝ)*V := by exact_mod_cast range.2.2.1
  obtain ⟨_,bL,bH⟩ := denominatorData bn
  have bl : V≤2*v.2 := by omega
  have bh : 4*v.2≤3*V := by omega
  have blr : (V:ℝ)≤2*v.2 := by exact_mod_cast bl
  have bhr : 4*(v.2:ℝ)≤3*V := by exact_mod_cast bh
  have sr : 12*(v.1:ℝ)≤11*v.2 := by exact_mod_cast sl
  have bp : 0<(v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt ab)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,id⟩
  · change _≤(v.2:ℝ); linarith only [blr]
  · change (v.2:ℝ)≤_; linarith only [bhr]
  · rw [id]; linarith only [lb]
  · rw [id]; linarith only [ub]
  · change |((v.1:ℤ):ℝ)/(v.2:ℤ)|≤11/12
    simp only [Int.cast_natCast,abs_div,abs_of_nonneg (Nat.cast_nonneg v.1 : (0:ℝ)≤v.1),abs_of_nonneg (Nat.cast_nonneg v.2 : (0:ℝ)≤v.2)]
    apply (div_le_iff₀ bp).mpr; linarith only [sr]

private theorem labelExact {j M V p Q r : ℕ} (v : ℕ×ℕ)
    (height : ActualThinPairs.height r Q (coefficients v)=p*(PhysicalRationalHistogram.numerator Q r p v:ℝ)) :
    ActualThinPairs.key j r Q M V (coefficients v)=label j M V p Q r v := by
  unfold ActualThinPairs.key ActualThinPairs.x ActualThinPairs.y label
  rw [height]
  simp only [coefficients,Int.cast_natCast,←Nat.cast_mul,Nat.floor_div_eq_div,
    denominatorBin,numeratorBin,RationalGridEnergy.bin]

private theorem closeDet {j V : ℕ} {v w : ℕ×ℕ} (jp : 0<j)
    (vb : 0<v.2) (wb : 0<w.2) (vV : v.2≤V) (wV : w.2≤V)
    (close : FifthOwnFieldCount.slopeGap v w<1/(j:ℝ)) :
    |(v.1:ℝ)*w.2-(w.1:ℝ)*v.2|≤(V:ℝ)^2/j := by
  let det := |(v.1:ℝ)*w.2-(w.1:ℝ)*v.2|
  let b := (v.2:ℝ)
  let B := (w.2:ℝ)
  have b0 : 0<b := Nat.cast_pos.mpr vb
  have B0 : 0<B := Nat.cast_pos.mpr wb
  have J0 := (Nat.cast_pos.mpr jp : (0:ℝ)<j)
  have eq : FifthOwnFieldCount.slopeGap v w=det/(b*B) := by
    unfold FifthOwnFieldCount.slopeGap
    rw [abs_sub_comm,show (v.1:ℝ)/v.2-(w.1:ℝ)/w.2=((v.1:ℝ)*B-(w.1:ℝ)*b)/(b*B) by
      change _/b-_/B=_; field_simp <;> ring,abs_div,abs_of_pos (mul_pos b0 B0)]
  rw [eq] at close
  have byV := mul_le_mul (Nat.cast_le.mpr vV : b≤(V:ℝ)) (Nat.cast_le.mpr wV : B≤(V:ℝ))
    B0.le (Nat.cast_nonneg V)
  apply (le_div_iff₀ J0).mpr
  change det*(j:ℝ)≤_
  have small := (div_lt_div_iff₀ (mul_pos b0 B0) J0).mp close
  nlinarith only [small,byV]

/-- Ordered pairs with different points and slope difference below one
mesh step. The exact numerator bins use the divided numerator p*k. -/
theorem subsetCount {N y M V p Q r : ℕ} (pp : 0<p) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (vp : 0<V) (jp : 0<ShortDescent.angleBins N) (S : Finset (ℕ×ℕ))
    (sub : S⊆points y M V p Q r) :
    let J := ShortDescent.angleBins N
    ((FifthOwnFieldCount.closePairs N S).card:ℝ)≤
      (13*(J:ℝ))*∑i∈range J,∑k∈range J,(population S (label J M V p Q r) (k,i))^2 := by
  intro J
  let key := label J M V p Q r
  let mp : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have pos (v) (hv : v∈S) := ActualThinPairs.position jp (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr vp)
    (box pp hQ hr (sub hv)).1
  have keyEq (v) (hv : v∈S) := @labelExact J M V p Q r v (box pp hQ hr (sub hv)).2
  have cover (v) (hv : v∈S) : key v∈grid J := by
    change label J M V p Q r v∈grid J
    rw [←keyEq v hv]; exact (pos v hv).1
  have contained (v) (hv : v∈S) (w) (hw : w∈S)
      (close : FifthOwnFieldCount.slopeGap v w<1/(J:ℝ)) : near J (key v) (key w) := by
    obtain ⟨x,hx,x1,x2⟩ := (pos v hv).2
    obtain ⟨z,hz,z1,z2⟩ := (pos w hw).2
    rw [keyEq v hv] at hx
    rw [keyEq w hw] at hz
    refine ⟨x,z,hx,hz,?_⟩
    rw [x1,x2,z1,z2]
    obtain ⟨_,va,_,_,vd,_⟩ := physical pp hQ hr (sub hv)
    obtain ⟨_,wa,_,_,wd,_⟩ := physical pp hQ hr (sub hw)
    have det := closeDet jp ((Nat.zero_le _).trans_lt va) ((Nat.zero_le _).trans_lt wa)
      (denominatorLe vd) (denominatorLe wd) close
    simpa only [ActualThinPairs.x,ActualThinPairs.y,ActualThinPairs.height,coefficients,Int.cast_natCast] using
      GridPointCounts.determinant v.1 v.2 w.1 w.2 r Q M V J (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr vp)
        (Nat.cast_pos.mpr jp) (Nat.cast_nonneg Q) (Nat.cast_le.mpr (fieldPrimeData hQ).2.2) det
  have sum : ((FifthOwnFieldCount.closePairs N S).card:ℝ)≤
      ∑v∈S,∑w∈S,if near J (key v) (key w) then 1 else 0 := by
    rw [show ((FifthOwnFieldCount.closePairs N S).card:ℝ)=
        ∑_vw∈FifthOwnFieldCount.closePairs N S,(1:ℝ) by simp]
    unfold FifthOwnFieldCount.closePairs
    rw [sum_filter]
    let f := fun a : (ℕ×ℕ)×(ℕ×ℕ) => if a.1≠a.2 ∧ FifthOwnFieldCount.slopeGap a.1 a.2<1/(J:ℝ) then (1:ℝ) else 0
    change (∑vw∈S×ˢS,f vw)≤_
    rw [Finset.sum_product (s:=S) (t:=S) (f:=f)]
    dsimp only [f]
    apply sum_le_sum;intro v hv
    apply sum_le_sum;intro w hw
    split
    · rename_i inside
      rw [if_pos (contained v hv w hw inside.2)]
    · split <;> norm_num
  have grouped := (GridPointCounts.regroup S (grid J) key cover (near J))
  rw [grouped] at sum
  have price := sum.trans (RootGridPairs.thinCells jp (population S key))
  simp only [grid,Finset.sum_product] at price
  rw [Finset.sum_comm] at price
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using price

/-- Ordered pairs with different points and slope difference below one
mesh step. The exact numerator bins use the divided numerator p*k. -/
theorem count {N y M V p Q r : ℕ} (pp : 0<p) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (vp : 0<V) (jp : 0<ShortDescent.angleBins N) :
    let J := ShortDescent.angleBins N
    let S := points y M V p Q r
    ((FifthOwnFieldCount.closePairs N S).card:ℝ)≤
      (13*(J:ℝ))*∑i∈range J,∑k∈range J,((cellPoints J y M V p Q r i k).card:ℝ)^2 := by
  intro J S
  let key := label J M V p Q r
  have price := subsetCount (N:=N) pp hQ hr vp jp S (Finset.Subset.refl _)
  have cells (i k : ℕ) : population S key (k,i)=((cellPoints J y M V p Q r i k).card:ℝ) := by
    unfold GridPointCounts.population cellPoints
    congr 2
    ext x; simp only [mem_filter,S,key,label,Prod.mk.injEq,and_comm]
  change _≤13*(J:ℝ)*∑i∈range J,∑k∈range J,(population S key (k,i))^2 at price
  simpa only [cells,Nat.cast_mul,Nat.cast_ofNat] using price

/-- Bound on one accepted rational draw, with the same grid as the scalar population. -/
theorem onGood {N y M V p Q r : ℕ} (pp : 0<p) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (vp : 0<V) (jp : 0<ShortDescent.angleBins N) (m : ℝ)
    (cap : ∀i∈range (ShortDescent.angleBins N),∀k∈range (ShortDescent.angleBins N),
      ((cellPoints (ShortDescent.angleBins N) y M V p Q r i k).card:ℝ)≤262145*m/(ShortDescent.angleBins N:ℝ)^2) :
    ((FifthOwnFieldCount.closePairs N (points y M V p Q r)).card:ℝ)≤
      13*(262145:ℝ)^2*m^2/(ShortDescent.angleBins N:ℝ) := by
  let J := ShortDescent.angleBins N
  have z : (J:ℝ)≠0 := (Nat.cast_pos.mpr jp : (0:ℝ)<J).ne'
  let c := 262145*m/(J:ℝ)^2
  have cells := sum_le_sum (s:=range J) (fun i hi => sum_le_sum (s:=range J)
    (fun k hk => pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ)≤(cellPoints J y M V p Q r i k).card)
        (cap i hi k hk) 2))
  change (∑i∈range J,∑k∈range J,((cellPoints J y M V p Q r i k).card:ℝ)^2)≤
    ∑_i∈range J,∑_k∈range J,c^2 at cells
  have bound := (count (N:=N) (y:=y) pp hQ hr vp jp).trans
    (mul_le_mul_of_nonneg_left cells (by positivity))
  apply bound.trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul,c]
  change _ = 13*262145^2*m^2/(J:ℝ)
  field_simp [z]
  ring

/-- This mean includes every rational draw, including all discarded rational histograms. -/
theorem onOriginal {N y M V p : ℕ} (pp : 0<p) (vp : 0<V) (jp : 0<ShortDescent.angleBins N)
    (bound : ℝ)
    (energy : originalMean M (fun Q r => ∑i∈range (ShortDescent.angleBins N),∑k∈range (ShortDescent.angleBins N),
      ((cellPoints (ShortDescent.angleBins N) y M V p Q r i k).card:ℝ)^2)≤bound) :
    originalMean M (fun Q r => ((FifthOwnFieldCount.closePairs N (points y M V p Q r)).card:ℝ))≤
      (13*(ShortDescent.angleBins N:ℝ))*bound := by
  let J := ShortDescent.angleBins N
  let E := fun Q r => ∑i∈range J,∑k∈range J,((cellPoints J y M V p Q r i k).card:ℝ)^2
  have h := originalMono M _ (fun Q r => (13*(J:ℝ))*E Q r) (fun Q hQ r hr =>
    count (N:=N) (y:=y) pp hQ hr vp jp)
  rw [originalScale] at h
  exact h.trans (mul_le_mul_of_nonneg_left energy (by positivity))
end FifthOwnThinGrid
#print axioms FifthOwnThinGrid.onGood
#print axioms FifthOwnThinGrid.onOriginal
#print axioms FifthOwnThinGrid.count
