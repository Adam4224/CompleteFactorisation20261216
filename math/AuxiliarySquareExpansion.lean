module

public import AuxiliaryNearTape
public import AuxiliaryProxyCap
public import OriginalMainWeightedAggregate

@[expose] public section

/-! Astra 6.2. Finite expansion of the original count for both auxiliary
sampling laws, including the lost mass of an exhausted unmarked tape. -/
noncomputable section
namespace AuxiliarySquareExpansion
open Filter Real Finset IntegerInputScales FifthIncoming AuxiliaryPrintedScales AuxiliaryPrintedProfile
open AuxiliaryFiniteTransfer (finite)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 1800000

def mass {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) :=
  if q=1 then (1:ℝ) else OriginalSignedRootTape.finiteMass N.size (noise N)
    (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)

theorem sum {ι : Type*} {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (S : Finset ι) (g : ι→(Fin (n+2)→ℤ)→ℝ) :
    finite (Q:=Q) (r:=r) N f s (fun x=>∑i∈S,g i x)=∑i∈S,finite (Q:=Q) (r:=r) N f s (g i) := by
  by_cases h : q=1
  · simp only [finite,if_pos h]
    exact FifthOwnFieldCount.meanSum _ _ _ S g
  · simp only [finite,if_neg h]
    exact OriginalUniformBandMix.rootMeanSum _ _ _ _ _

theorem mono {n q Q r : ℕ} {N : ℕ} (j0 : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0≤mass (Q:=Q) (r:=r) N f s) {u v : (Fin (n+2)→ℤ)→ℝ} (h : ∀x,u x≤v x) :
    finite (Q:=Q) (r:=r) N f s u≤finite (Q:=Q) (r:=r) N f s v := by
  have σp : 0<noise N := Nat.pow_pos (by decide)
  by_cases q1 : q=1
  · simp only [finite,if_pos q1]
    exact FifthOwnFieldCount.meanMono σp j0 u v h
  · simp only [finite,if_neg q1]
    simp only [mass,if_neg q1] at mp
    exact OriginalUniformBandMix.rootMeanMono σp j0 _ mp h

theorem constant {n q Q r : ℕ} {N : ℕ} (j0 : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) {c : ℝ} (c0 : 0≤c) :
    finite (Q:=Q) (r:=r) N f s (fun _=>c)≤c := by
  by_cases q1 : q=1
  · simp only [finite,if_pos q1]
    have h := FifthOwnFieldCount.meanScale (noise N) N.size (n+2) c (fun _=>1)
    simp only [mul_one] at h
    change FifthOwnFieldCount.finiteMean _ _ _ (fun _=>c)≤c
    rw [h]
    exact mul_le_of_le_one_right c0 (FifthOwnFieldCount.completionLeOne (Nat.pow_pos (by decide)) j0)
  · simp only [finite,if_neg q1]
    simp only [mass,if_neg q1] at mp
    exact (OriginalUniformBandMix.rootMeanConst _ mp c).le

theorem add {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (u v : (Fin (n+2)→ℤ)→ℝ) : finite (Q:=Q) (r:=r) N f s (fun x=>u x+v x)=
    finite (Q:=Q) (r:=r) N f s u+finite (Q:=Q) (r:=r) N f s v := by
  let g (i : Bool) := if i then u else v
  have h := sum (Q:=Q) (r:=r) N f s Finset.univ g
  simpa [Fintype.sum_bool,g,add_comm] using h

theorem addBound {n q Q r : ℕ} {N : ℕ} (j0 : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) {u v : (Fin (n+2)→ℤ)→ℝ} {c : ℝ} (c0 : 0≤c)
    (h : ∀x,u x≤v x+c) :
    finite (Q:=Q) (r:=r) N f s u≤finite (Q:=Q) (r:=r) N f s v+c := by
  have z := mono (Q:=Q) (r:=r) j0 f s mp.le h
  rw [add N f s v (fun _=>c)] at z
  exact z.trans (add_le_add_right (constant j0 f s mp c0) _)

theorem square {n q Q r : ℕ} {N : ℕ} (j0 : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) (S : Finset (ℕ×ℕ)) (F : (ℕ×ℕ)→(Fin (n+2)→ℤ)→ℝ)
    {a b c : ℝ} (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (unit : ∀v∈S,∀x,|F v x|≤1)
    (diag : 1<S.card → ∀v∈S,finite (Q:=Q) (r:=r) N f s (fun x=>F v x*F v x)≤a)
    (near : ∀v∈S,∀w∈S,FifthChildSlopeGrid.close (ShortDescent.angleBins N) v w →
      finite (Q:=Q) (r:=r) N f s (fun x=>F v x*F w x)≤b)
    (far : ∀v∈S,∀w∈S,v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      finite (Q:=Q) (r:=r) N f s (fun x=>F v x*F w x)≤c) :
    finite (Q:=Q) (r:=r) N f s (fun x=>(∑v∈S,F v x)^2)≤
      1+a*S.card+b*(FifthOwnFieldCount.closePairs N S).card+c*(S.card:ℝ)^2 := by
  by_cases many : 1<S.card
  · have z := OriginalMainWeightedAggregate.squareByPairs (ShortDescent.angleBins N)
      (finite (Q:=Q) (r:=r) N f s) S F a b c (sum N f s) c0 (diag many) near far
    have same : FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S=FifthOwnFieldCount.closePairs N S := by
      unfold FifthChildSlopeGrid.pairSet FifthOwnFieldCount.closePairs
      exact Finset.filter_congr (fun _ _ => Iff.rfl)
    rw [same] at z
    linarith only [z]
  · have small : (S.card:ℝ)≤1 := by exact_mod_cast (le_of_not_gt many)
    have z := mono (Q:=Q) (r:=r) j0 f s mp.le (fun x=>show (∑v∈S,F v x)^2≤1 by
      have u := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=S) (fun v hv=>unit v hv x))
      rw [sum_const,nsmul_eq_mul,mul_one] at u
      rw [←sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (u.trans small) 2).trans_eq (one_pow 2))
    have h := z.trans (constant j0 f s mp (by norm_num : (0:ℝ)≤1))
    linarith only [h,mul_nonneg a0 (Nat.cast_nonneg S.card : (0:ℝ)≤_),
      mul_nonneg b0 (Nat.cast_nonneg (FifthOwnFieldCount.closePairs N S).card : (0:ℝ)≤_),
      mul_nonneg c0 (sq_nonneg (S.card:ℝ))]

theorem withProxy {n q Q r : ℕ} {N : ℕ} (j0 : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) (S : Finset (ℕ×ℕ))
    (F A : (ℕ×ℕ)→(Fin (n+2)→ℤ)→ℝ) {u a b c k l : ℝ}
    (u0 : 0≤u) (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (dk : k+u≤a) (nk : l+u^2≤b)
    (point : ∀v∈S,∀x,|F v x|≤1 ∧ 0≤A v x ∧ 0≤A v x-F v x ∧ A v x-F v x≤u)
    (pair : ∀v∈S,∀w∈S,v≠w →
      finite (Q:=Q) (r:=r) N f s (fun x=>A v x*A w x)≤l ∧ finite (Q:=Q) (r:=r) N f s (A v)≤k)
    (far : ∀v∈S,∀w∈S,v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      finite (Q:=Q) (r:=r) N f s (fun x=>F v x*F w x)≤c) :
    finite (Q:=Q) (r:=r) N f s (fun x=>(∑v∈S,F v x)^2)≤
      1+a*S.card+b*(FifthOwnFieldCount.closePairs N S).card+c*(S.card:ℝ)^2 := by
  apply square j0 f s mp S F a0 b0 c0 (fun v hv x=>(point v hv x).1) _ _ far
  · intro many v hv
    have ne : ∃w∈S,v≠w := by
      by_contra! h
      have sub : S⊆{v} := fun w hw=>mem_singleton.mpr (h w hw).symm
      have z := card_le_card sub
      rw [card_singleton] at z
      exact (not_le_of_gt many) z
    obtain ⟨w,hw,nw⟩ := ne
    have z := addBound (Q:=Q) (r:=r) j0 f s mp (u:=fun x=>F v x*F v x) (v:=A v) u0
      (fun x=>by
        obtain ⟨one,nonnegative,pos,cap⟩ := point v hv x
        have h := mul_le_mul_of_nonneg_right one (abs_nonneg (F v x))
        rw [←pow_two,sq_abs,one_mul] at h
        have ax : |F v x|≤A v x+(A v x-F v x) := abs_le.mpr (by constructor <;> linarith only [pos,nonnegative])
        change F v x*F v x≤A v x+u
        nlinarith only [h,ax,cap])
    exact z.trans ((add_le_add_left (pair v hv w hw nw).2 u).trans dk)
  · intro v hv w hw close
    have z := addBound (Q:=Q) (r:=r) j0 f s mp (u:=fun x=>F v x*F w x) (v:=fun x=>A v x*A w x) (sq_nonneg u)
      (fun x=>by
        obtain ⟨_,v0,pv,vc⟩ := point v hv x
        obtain ⟨_,w0,pw,wc⟩ := point w hw x
        have z := mul_le_mul vc wc pw u0
        change F v x*F w x≤A v x*A w x+u^2
        nlinarith only [z,mul_nonneg v0 pw,mul_nonneg w0 pv])
    exact z.trans ((add_le_add_left (pair v hv w hw close.1).1 _).trans nk)

end AuxiliarySquareExpansion
#print axioms AuxiliarySquareExpansion.square
#print axioms AuxiliarySquareExpansion.withProxy
