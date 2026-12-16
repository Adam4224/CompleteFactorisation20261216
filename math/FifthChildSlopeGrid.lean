module

public import FifthChildRationalGrid

@[expose] public section

/-! Astra 6.2. Exact slope-close ordered pairs in the first queried child. -/
noncomputable section
namespace FifthChildSlopeGrid
open Filter Real Finset FifthWindowCase FifthIncoming
open FifthChildRationalPopulation FifthChildRationalGrid
open FifthOwnRationalPopulation (mesh meshRanges workScale)
open scoped Classical BigOperators Topology
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def close (j : ℕ) (v w : ℕ×ℕ) : Prop :=
  v≠w ∧ |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|<1/(j:ℝ)

def pairSet (j : ℕ) (S : Finset (ℕ×ℕ)) :=
  (S.product S).filter (fun vw => close j vw.1 vw.2)

theorem pairSetCard (j : ℕ) (S : Finset (ℕ×ℕ)) :
    (pairSet j S).card=StrongConcentration.thinCount S (fun v => S.filter (close j v)) := by
  unfold pairSet StrongConcentration.thinCount
  simp only [card_eq_sum_ones,sum_filter,mem_filter]
  change (∑ a∈S ×ˢ S, if close j a.1 a.2 then 1 else 0)=_
  rw [Finset.sum_product]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w hw
  simp only [hw,true_and]

private theorem slopeDet {j V : ℕ} {v w : ℕ×ℕ}
    (bp : 0<(v.2:ℝ)) (ep : 0<(w.2:ℝ)) (bv : (v.2:ℝ)≤V) (ev : (w.2:ℝ)≤V)
    (gap : close j v w) :
    |(v.1:ℝ)*w.2-(w.1:ℝ)*v.2|≤(V:ℝ)^2/j := by
  have eq : (v.2:ℝ)*w.2*((w.1:ℝ)/w.2-(v.1:ℝ)/v.2)=(w.1:ℝ)*v.2-(v.1:ℝ)*w.2 := by
    field_simp [bp.ne',ep.ne']
  rw [abs_sub_comm,←eq,abs_mul,abs_of_nonneg (mul_nonneg bp.le ep.le)]
  have size : (v.2:ℝ)*w.2≤(V:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul bv ev ep.le (Nat.cast_nonneg V)
  exact (mul_le_mul size gap.2.le (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem physicalClose {q y j M V Q r : ℕ} [Fact q.Prime] (jp : 0<j) (vp : 0<V)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) :
    ((pairSet j (childBox q y M V Q r s)).card:ℝ)≤
      13*(j:ℝ)*∑i∈range j,∑k∈range j,(cellCount q y j M V Q r i k s:ℝ)^2 := by
  let P := childBox q y M V Q r s
  let key := label j M V Q r
  have mp : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have vp' : 0<(V:ℝ) := Nat.cast_pos.mpr vp
  have j0 : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have B (v : ℕ×ℕ) (hv : v∈P) := (boxGeometry hQ hr s hs hv).1
  have pos (v) (hv : v∈P) := ActualThinPairs.position jp (Nat.cast_pos.mpr mp) vp' (B v hv)
  have keys (v) (hv : v∈P) := @labelExact j M V Q r v (boxGeometry hQ hr s hs hv).2
  have cover (v) (hv : v∈P) : key v∈RootGridPairs.grid j := by
    change label j M V Q r v∈RootGridPairs.grid j
    rw [←keys v hv]
    exact (pos v hv).1
  have bnds (v) (hv : v∈P) : 0<(v.2:ℝ) ∧ (v.2:ℝ)≤V := by
    obtain ⟨lo,hi,_,_,_⟩ := B v hv
    change (V:ℝ)/2≤(v.2:ℝ) at lo
    change (v.2:ℝ)≤3*(V:ℝ)/4 at hi
    constructor <;> linarith only [lo,hi,vp']
  have edges (v) (hv : v∈P) (w) (hw : w∈P) (e : w∈P.filter (close j v)) :
      RootGridPairs.near j (key v) (key w) := by
    obtain ⟨a,ha,a1,a2⟩ := (pos v hv).2
    obtain ⟨b,hb,b1,b2⟩ := (pos w hw).2
    rw [keys v hv] at ha
    rw [keys w hw] at hb
    refine ⟨a,b,ha,hb,?_⟩
    rw [a1,a2,b1,b2]
    have ⟨bv,vV⟩ := bnds v hv
    have ⟨bw,wV⟩ := bnds w hw
    have dt := slopeDet bv bw vV wV (mem_filter.mp e).2
    simpa only [ActualThinPairs.x,ActualThinPairs.y,ActualThinPairs.height,pairPoint,Int.cast_natCast] using
      GridPointCounts.determinant v.1 v.2 w.1 w.2 r Q M V j (Nat.cast_pos.mpr mp) vp'
        j0 (Nat.cast_nonneg Q) (Nat.cast_le.mpr (fieldPrimeData hQ).2.2) dt
  have bound := GridPointCounts.thin P j jp key cover (fun v => P.filter (close j v)) edges
  have exactCell (i k : ℕ) : GridPointCounts.population P key (k,i)=(cellCount q y j M V Q r i k s:ℝ) := by
    unfold GridPointCounts.population
    rw [physicalCell hQ hr s hs]
  simp only [RootGridPairs.grid,Finset.sum_product] at bound
  rw [Finset.sum_comm] at bound
  rw [pairSetCard]
  simpa only [exactCell,Nat.cast_mul,Nat.cast_ofNat] using bound

def actualClose (N q Q r : ℕ) (s : ZMod q) : ℝ :=
  (pairSet (ShortDescent.angleBins N) (childBox q (Cutoff N) (Height N) (Width N) Q r s)).card

theorem actualSlopeOriginalLaw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀ᶠ N : ℕ in atTop,∀q : Octave N,
      (by letI : Fact q.val.Prime := ⟨(octData q).1⟩
          exact markedMean q.val (Height N) (fun Q r s => if gridBad C N q.val Q r s then 1 else 0)≤
            exp (-workScale N/4000000)) ∧
      (∀ Q∈fieldPrimes (Height N),∀r∈offsets (Height N),∀s : ZMod q.val,
        admissible q.val Q r s → ¬gridBad C N q.val Q r s →
        actualClose N q.val Q r s≤13*(524290:ℝ)^2*(m N q.val)^2/(ShortDescent.angleBins N:ℝ)) ∧
      (by letI : Fact q.val.Prime := ⟨(octData q).1⟩
          exact markedMean q.val (Height N) (actualClose N q.val)≤
            13*(2*(524289:ℝ)^2+2)*(m N q.val)^2/(ShortDescent.angleBins N:ℝ)) := by
  obtain ⟨C,C0,g⟩ := originalGridLaw rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [g,arithmetic,meshRanges] with N law ar size
  intro q
  letI : Fact q.val.Prime := ⟨(octData q).1⟩
  let M := Height N
  let V := Width N
  let J := mesh N
  let ref := m N q.val
  have jp : 0<J := (by decide : 0<2).trans_le size.1
  have jpos : 0<(J:ℝ) := Nat.cast_pos.mpr jp
  have vp : 0<V := (by decide : 0<32).trans_le (ar q).widthLarge
  obtain ⟨bad,cap,moment⟩ := law q
  have thin (Q r : ℕ) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q.val) (hs : admissible q.val Q r s) :
      actualClose N q.val Q r s≤13*(J:ℝ)*∑i∈range J,∑k∈range J,(actualCount N q.val Q r i k s:ℝ)^2 :=
    physicalClose jp vp hQ hr s hs
  refine ⟨bad,?_,?_⟩
  · intro Q hQ r hr s hs good
    let K := 524290*ref/(J:ℝ)^2
    have l (i k : ℕ) (hi : i∈range J) (hk : k∈range J) :
        (actualCount N q.val Q r i k s:ℝ)^2≤K^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (cap Q hQ r hr s hs good i hi k hk) 2
    have h := sum_le_sum (s:=range J) (fun i hi => sum_le_sum (s:=range J) (fun k hk => l i k hi hk))
    have a := mul_le_mul_of_nonneg_left h (show 0≤13*(J:ℝ) by positivity)
    apply (thin Q r hQ hr s hs).trans (a.trans_eq ?_)
    simp only [sum_const,card_range,nsmul_eq_mul,K]
    change _=13*(524290:ℝ)^2*ref^2/(J:ℝ)
    field_simp [jpos.ne']
  · let F := fun Q r s => ∑i∈range J,∑k∈range J,(actualCount N q.val Q r i k s:ℝ)^2
    have a := markedMono q.val M (actualClose N q.val) (fun Q r s => 13*(J:ℝ)*F Q r s)
      (fun Q hQ r hr s hs => thin Q r hQ hr s hs)
    rw [markedScale] at a
    have b := mul_le_mul_of_nonneg_left moment (show 0≤13*(J:ℝ) by positivity)
    apply a.trans (b.trans_eq ?_)
    change 13*(J:ℝ)*((2*(524289:ℝ)^2+2)*ref^2/(J:ℝ)^2)=13*(2*(524289:ℝ)^2+2)*ref^2/(J:ℝ)
    field_simp [jpos.ne']

end FifthChildSlopeGrid
#print axioms FifthChildSlopeGrid.actualSlopeOriginalLaw
