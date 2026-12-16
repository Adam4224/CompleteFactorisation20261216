module

public import OriginalSignedRootTape
public import FifthOwnFieldCount
public import CompleteBandMoment

@[expose] public section

/-! Astra 6.2. A finite family of complete parent bands on one original
coefficient tape, with one shared completion and affine-root mask. -/
noncomputable section
namespace OriginalUniformBandMix

open Finset Real OriginalSignedRootTape
open scoped Classical BigOperators

theorem rootMeanSum {ι : Type*} {d : ℕ} (j σ : ℕ) (R : Set (Fin d→ℤ))
    (S : Finset ι) (f : ι→(Fin d→ℤ)→ℝ) :
    finiteMean j σ R (fun a => ∑i∈S,f i a)=∑i∈S,finiteMean j σ R (f i) := by
  have mask : R.indicator (fun a => ∑i∈S,f i a)=(fun a => ∑i∈S,R.indicator (f i) a) := by
    funext a
    by_cases ha : a∈R
    · simp only [Set.indicator_of_mem ha]
    · simp only [Set.indicator_of_notMem ha,sum_const_zero]
  unfold finiteMean
  rw [mask]
  change FifthOwnFieldCount.finiteMean σ j d (fun a => ∑i∈S,R.indicator (f i) a)/finiteMass j σ R=_
  rw [FifthOwnFieldCount.meanSum,sum_div]
  rfl

theorem rootMeanMono {d j σ : ℕ} (σp : 0<σ) (jp : 0<j) (R : Set (Fin d→ℤ))
    (rp : 0≤finiteMass j σ R) {f g : (Fin d→ℤ)→ℝ} (le : ∀x,f x≤g x) :
    finiteMean j σ R f≤finiteMean j σ R g := by
  unfold finiteMean
  apply div_le_div_of_nonneg_right _ rp
  apply FifthOwnFieldCount.meanMono σp jp
  intro x
  by_cases h : x∈R
  · simpa only [Set.indicator_of_mem h] using le x
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]

theorem rootMeanConst {d j σ : ℕ} (R : Set (Fin d→ℤ)) (rp : 0<finiteMass j σ R) (b : ℝ) :
    finiteMean j σ R (fun _ => b)=b := by
  have mask : R.indicator (fun _ => b)=(fun x => b*R.indicator (fun _ => (1:ℝ)) x) := by
    funext x
    by_cases h : x∈R <;> simp [Set.indicator,h]
  unfold finiteMean
  rw [mask]
  change FifthOwnFieldCount.finiteMean σ j d (fun x => b*R.indicator (fun _ => (1:ℝ)) x)/finiteMass j σ R=b
  rw [FifthOwnFieldCount.meanScale,mul_div_assoc]
  change b*(finiteMass j σ R/finiteMass j σ R)=b
  rw [div_self rp.ne',mul_one]

theorem rootMeanScale {d : ℕ} (j σ : ℕ) (R : Set (Fin d→ℤ))
    (c : ℝ) (f : (Fin d→ℤ)→ℝ) :
    finiteMean j σ R (fun a => c*f a)=c*finiteMean j σ R f := by
  have mask : R.indicator (fun a => c*f a)=(fun a => c*R.indicator f a) := by
    funext a
    by_cases ha : a∈R
    · simp only [Set.indicator_of_mem ha]
    · simp only [Set.indicator_of_notMem ha,mul_zero]
  unfold finiteMean
  rw [mask]
  change FifthOwnFieldCount.finiteMean σ j d (fun a => c*R.indicator f a)/finiteMass j σ R=_
  rw [FifthOwnFieldCount.meanScale,mul_div_assoc]
  rfl

/-- Sum the actual observable over the disjoint complete bands.
The single-large-parent rule still applies to the resulting union. -/
theorem markedUnion {ι : Type*} (S : Finset ι) (J : ι→Finset ℕ) (y n : ℕ)
    (w : ℕ→ℝ) (dis : (S:Set ι).PairwiseDisjoint J)
    (ad : ∀i∈S,∀p∈J i,p.Prime ∧ y<p)
    (weights : ∀i∈S,∀p∈J i,0≤w p ∧ w p≤1) :
    (∑i∈S,ScalarPopulations.marked y (J i) w n)=ScalarPopulations.marked y (S.biUnion J) w n ∧
    0≤(∑i∈S,ScalarPopulations.marked y (J i) w n) ∧
    (∑i∈S,ScalarPopulations.marked y (J i) w n)≤1 := by
  have eq : (∑i∈S,ScalarPopulations.marked y (J i) w n)=
      ScalarPopulations.marked y (S.biUnion J) w n := by
    unfold ScalarPopulations.marked
    rw [sum_biUnion]
    exact dis
  refine ⟨eq,?_⟩
  rw [eq]
  apply ScalarPopulations.markedUnit
  · intro p h
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp h
    exact ad i hi p hp
  · intro p h
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp h
    exact weights i hi p hp

/-- Deterministic weighted band selection on the same tape. The
references add, with no independence or band count factor. -/
theorem mixed {ι ι' : Type*} {d : ℕ} (j σ : ℕ) (R : Set (Fin d→ℤ))
    (S : Finset ι) (S' : Finset ι') (f : ι→(Fin d→ℤ)→ℝ)
    (g : ι'→(Fin d→ℤ)→ℝ) (w a : ι→ℝ) (w' b : ι'→ℝ) (error : ℝ)
    (w0 : ∀i∈S,0≤w i) (w'0 : ∀j∈S',0≤w' j)
    (pair : ∀i∈S,∀k∈S',|finiteMean j σ R (fun t => f i t*g k t)|≤error*(a i*b k)) :
    |finiteMean j σ R (fun t => (∑i∈S,w i*f i t)*(∑k∈S',w' k*g k t))|≤
      error*((∑i∈S,w i*a i)*(∑k∈S',w' k*b k)) := by
  have expand : (fun t => (∑i∈S,w i*f i t)*(∑k∈S',w' k*g k t))=
      (fun t => ∑i∈S,∑k∈S',(w i*w' k)*(f i t*g k t)) := by
    funext t
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [expand,rootMeanSum]
  simp_rw [rootMeanSum j σ R S',rootMeanScale]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro k hk
  have z := mul_nonneg (w0 i hi) (w'0 k hk)
  rw [abs_mul,abs_of_nonneg z]
  exact (mul_le_mul_of_nonneg_left (pair i hi k hk) z).trans_eq (by ring)

end OriginalUniformBandMix

#print axioms OriginalUniformBandMix.markedUnion
#print axioms OriginalUniformBandMix.mixed
