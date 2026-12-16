module

public import PhysicalGuardFibres

@[expose] public section

/-! Astra 6.2. Original mass of a coefficient guard on a compatible
root system, after summing over all possible coarse residues. -/
noncomputable section
namespace PhysicalGuardFamily
open Finset Real PhysicalGuardCRT PhysicalGuardFibres RootLikelihood ResidueVectorMass
open GaussianFibres BoundedGaussian CoefficientLaw
open scoped Classical BigOperators
variable {d m p : ℕ} [NeZero p] (cop : m.Coprime p) (cut : (Fin d→ZMod p)→ZMod p)

private theorem unique {v w : Fin (d+1)→ZMod m} {s t : Fin d→ZMod p}
    (e : joined cop cut v s=joined cop cut w t) : v=w ∧ s=t := by
  have pair (j : Fin (d+1)) := (ZMod.chineseRemainder cop).symm.injective (congrFun e j)
  exact ⟨funext (fun j=>congrArg Prod.fst (pair j)),funext (fun i=>congrArg Prod.snd (pair i.succ))⟩

theorem weighted_family (m0 : 0<m) (p0 : 0<p) {σ : ℝ} (ms : (m:ℝ)≤σ)
    (S : Finset (Fin (d+1)→ZMod m)) :
    ∑w∈bad cop cut S,∏j,part σ (w j) ≤
      (6*(1/(p:ℝ)+(m:ℝ)/σ))*∑v∈S,∏j,part σ (v j) := by
  have dis : (S:Set _).PairwiseDisjoint (fun v=>(univ.image (joined cop cut v))) := by
    intro v _ w _ ne
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨s,_,hs⟩:=mem_image.mp hz
    obtain ⟨t,_,ht⟩:=mem_image.mp hw
    exact ne (unique cop cut (hs.trans ht.symm)).1
  rw [bad,sum_biUnion dis,mul_sum]
  apply sum_le_sum
  intro v _
  rw [sum_image (fun s _ t _ h=>(unique cop cut h).2)]
  exact atom_bound cop cut m0 p0 ms v

def mass {k d : ℕ} (σ : ℝ) (S : Finset (Fin d→ZMod k)) :=
  (∑'x : Fin d→ℤ,raw σ x*(S:Set (Fin d→ZMod k)).indicator (fun _=>(1:ℝ)) (residues k x))/(total σ)^d

theorem exact_mass {k d : ℕ} (σ : ℝ) (one : 1≤σ) (S : Finset (Fin d→ZMod k)) :
    mass σ S = (∑v∈S,∏j,part σ (v j))/(total σ)^d := by
  rw [mass,selected one S,sum_div]
  apply sum_congr rfl
  intro v _
  simp [RootLikelihood.probability,prod_div_distrib]

theorem original (m0 : 0<m) (p0 : 0<p) {σ : ℝ} (ms : (m:ℝ)≤σ)
    (S : Finset (Fin (d+1)→ZMod m)) :
    mass σ (bad cop cut S) ≤ (6*(1/(p:ℝ)+(m:ℝ)/σ))*mass σ S := by
  have one : 1≤σ := (Nat.one_le_cast.mpr m0).trans ms
  rw [exact_mass _ one,exact_mass _ one,mul_div_assoc']
  exact div_le_div_of_nonneg_right (weighted_family cop cut m0 p0 ms S)
    (pow_nonneg (tsum_nonneg (fun _=>(exp_pos _).le)) _)

end PhysicalGuardFamily
