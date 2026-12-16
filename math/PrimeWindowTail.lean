module

public import PrimeFrequencyWeights

@[expose] public section

/-! Astra 6.2. The total weight of the whole discarded part of the
finite cyclic spectrum, including both signs of the frequency. -/
noncomputable section
namespace PrimeWindowTail
open Finset CyclicPrimeWindow PrimeFrequencyWeights
open scoped BigOperators Classical

def sqTerm (i : ℕ) : ℝ := 1/(i:ℝ)^2

theorem sumTail (t : ℕ) (tp : 0<t) (N : ℕ) :
    ∑i∈Ioc t N,sqTerm i≤1/(t:ℝ) := by
  by_cases small : N<t
  · rw [Ioc_eq_empty (by omega),sum_empty];positivity
  have start : t≤N := by omega
  suffices strong : ∑i∈Ioc t N,sqTerm i≤1/(t:ℝ)-1/(N:ℝ) by
    exact strong.trans (sub_le_self _ (by positivity))
  clear small
  induction N, start using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have kp : (0:ℝ)<k := Nat.cast_pos.mpr (tp.trans_le h)
    have sp : 0<(k:ℝ)+1 := by linarith
    have one : 1/((k:ℝ)+1)^2≤1/(k:ℝ)-1/((k:ℝ)+1) := by
      rw [one_div,one_div,one_div,inv_sub_inv kp.ne' sp.ne',show (k:ℝ)+1-k=1 by ring,←one_div]
      apply one_div_le_one_div_of_le (mul_pos kp sp)
      nlinarith only [sp.le]
    rw [show Ioc t (k+1)=insert (k+1) (Ioc t k) by
      ext i;simp only [mem_Ioc,mem_insert];omega,sum_insert (by simp)]
    unfold sqTerm at *
    push_cast
    linarith only [ih,one]

theorem distanceTail {M : ℕ+} (t : ℕ) (tp : 0<t) :
    let V := univ.filter (fun j : G M => t<distance j)
    ∑j∈V,sqTerm (distance j)≤2/(t:ℝ) := by
  intro V
  let Q := Ioc t (M:ℕ)
  have fitA (j) (hj : j∈V) : ZMod.val j∈Q := by
    have o := (mem_filter.mp hj).2
    exact mem_Ioc.mpr ⟨o.trans_le (min_le_left _ _),(ZMod.val_lt j).le⟩
  have fitB (j) (hj : j∈V) : ((M:ℕ)-ZMod.val j)∈Q := by
    have o := (mem_filter.mp hj).2
    exact mem_Ioc.mpr ⟨o.trans_le (min_le_right _ _),Nat.sub_le _ _⟩
  have injA : Set.InjOn (fun j : G M => j.val) (↑V) := fun _ _ _ _ h => ZMod.val_injective _ h
  have injB : Set.InjOn (fun j : G M => (M:ℕ)-j.val) (↑V) := by
    intro x _ y _ h
    apply ZMod.val_injective
    change (M:ℕ)-x.val=(M:ℕ)-y.val at h
    have a := ZMod.val_lt x
    have b := ZMod.val_lt y
    omega
  have part (f : G M→ℕ) (fit : ∀j∈V,f j∈Q) (inj : Set.InjOn f (↑V)) :
      (∑j∈V,sqTerm (f j))≤1/(t:ℝ) := by
    rw [←sum_image inj]
    exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fit)
      (fun i _ _ => show 0≤sqTerm i by unfold sqTerm;positivity)).trans (sumTail t tp _)
  have a := part _ fitA injA
  have b := part _ fitB injB
  have per (j : G M) : sqTerm (distance j)≤sqTerm j.val+sqTerm ((M:ℕ)-j.val) := by
    unfold distance
    rcases le_total j.val ((M:ℕ)-j.val) with x|x
    · rw [min_eq_left x];apply le_add_of_nonneg_right;unfold sqTerm;positivity
    · rw [min_eq_right x];apply le_add_of_nonneg_left;unfold sqTerm;positivity
  have bound := sum_le_sum (s := V) (fun j _ => per j)
  rw [sum_add_distrib] at bound
  exact bound.trans ((add_le_add a b).trans_eq (by ring))

theorem high {M : ℕ+} {m : ℕ} (mp : 0<m) (hm : m≤(M:ℕ)) (t : ℕ) (tp : 0<t) :
    (∑j∈univ.filter (fun j : G M => t<distance j),coefficient (block M m) j)≤
      (M:ℕ)/(2*(m:ℝ)*t) := by
  let C : ℝ := (M:ℕ)/(4*(m:ℝ))
  have cz : 0≤C := by dsimp [C];positivity
  have d := distanceTail (M := M) t tp
  have per (j : G M) (h : t<distance j) : coefficient (block M m) j≤C*sqTerm (distance j) := by
    apply (inverseSquare mp hm j (tp.trans h)).trans_eq
    unfold sqTerm;dsimp [C];ring
  apply (sum_le_sum (fun j hj => per j (mem_filter.mp hj).2)).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left d cz).trans_eq
  dsimp [C];ring

end PrimeWindowTail
#print axioms PrimeWindowTail.sumTail
#print axioms PrimeWindowTail.high
