module

public import FibreWeights

@[expose] public section

/-! Astra 6.2. Reindexing normalized supported coefficient masses,
including signed observations. -/
noncomputable section
namespace FibreReindex
open FibreWeights
open scoped Classical

theorem rangeMean {α β : Type*} (g : α→β) (inj : Function.Injective g)
    (b f : β→ℝ) :
    mean ((Set.range g).indicator b) f=mean (fun i => b (g i)) (fun i => f (g i)) := by
  have rew (j : β) : (Set.range g).indicator b j*f j =
      (Set.range g).indicator (fun j => b j*f j) j := by
    by_cases h : j∈Set.range g <;> simp [Set.indicator,h]
  unfold mean
  simp_rw [rew]
  rw [←tsum_subtype,←tsum_subtype,tsum_range (fun j => b j*f j) inj,tsum_range b inj]

theorem scaleMean {α : Type*} {k : ℝ} (nz : k≠0) (b f : α→ℝ) :
    mean (fun i => k*b i) f=mean b f := by
  unfold mean
  simp_rw [mul_assoc,tsum_mul_left]
  exact mul_div_mul_left _ _ nz

end FibreReindex
#print axioms FibreReindex.rangeMean
