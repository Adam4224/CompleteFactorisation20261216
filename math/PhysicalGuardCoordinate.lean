module

public import PhysicalGuardConditional

@[expose] public section

/-! Astra 6.2. A guard may single out any one coefficient of the
root-conditioned finite field proposal. The other coordinates may
jointly determine the one excluded value. -/
noncomputable section
namespace PhysicalGuardCoordinate
open Finset Real PhysicalGuardFamily PhysicalGuardConditional ResidueVectorMass
open GaussianFibres BoundedGaussian PhysicalFiniteSampler FiniteGaussianRoot
open FiniteGaussianCost VectorCoefficientLaw SamplerTransfer CompatibleFiniteRoots
open RootLikelihood (total)
open CoefficientLaw (raw factor)
open scoped Classical BigOperators

def act {d : ℕ} (e : Equiv.Perm (Fin d)) (V : Type*) : (Fin d→V)≃(Fin d→V) where
  toFun x i := x (e i)
  invFun x i := x (e.symm i)
  left_inv x := funext (fun _=>by simp)
  right_inv x := funext (fun _=>by simp)

theorem raw_act {d : ℕ} (e : Equiv.Perm (Fin d)) (σ : ℝ) (x : Fin d→ℤ) :
    raw σ (act e ℤ x)=raw σ x := by
  simp only [factor]
  exact Equiv.prod_comp e (fun i=>gaussian σ (x i:ℝ))

private theorem member {d m : ℕ} (e : Equiv.Perm (Fin d)) (S : Finset (Fin d→ZMod m)) (x : Fin d→ℤ) :
    residues m (act e ℤ x)∈S.map (act e (ZMod m)).toEmbedding ↔ residues m x∈S := by
  change (act e (ZMod m) (residues m x))∈_ ↔ _
  exact mem_map' (act e (ZMod m)).toEmbedding (a:=residues m x) (s:=S)

def restrict {d m : ℕ} (S : Finset (Fin d→ZMod m)) : Set (Fin d→ℤ) :=
  {x | residues m x∈S}

theorem integral {d m : ℕ} (e : Equiv.Perm (Fin d)) (S : Finset (Fin d→ZMod m))
    (σ : ℝ) (f : (Fin d→ℤ)→ℝ) :
    (∑'x,raw σ x*(restrict (S.map (act e (ZMod m)).toEmbedding)).indicator f x) =
      ∑'x,raw σ x*(restrict S).indicator (fun x=>f (act e ℤ x)) x := by
  rw [←(act e ℤ).tsum_eq (fun x=>raw σ x*(restrict (S.map (act e (ZMod m)).toEmbedding)).indicator f x)]
  apply tsum_congr;intro x
  simp only [restrict,Set.indicator,Set.mem_setOf_eq,member,raw_act]

theorem ideal {d m p : ℕ} [NeZero p] (e : Equiv.Perm (Fin (d+1)))
    (cop : m.Coprime p) (cut : (Fin d→ZMod p)→ZMod p)
    (m0 : 0<m) (p0 : 0<p) {σ : ℝ} (ms : (m:ℝ)≤σ) (S : Finset (Fin (d+1)→ZMod m))
    (support : 0<mass σ S) :
    FibreWeights.conditioned (raw σ) id (restrict S)
      (fun x=>fails cut (act e ℤ x))≤6*(1/(p:ℝ)+(m:ℝ)/σ) := by
  let S' := S.map (act e (ZMod m)).toEmbedding
  have den := integral e S σ (fun _=>1)
  have pos : 0<mass σ S' := by
    change 0<(∑'x,raw σ x*(restrict S').indicator (fun _=>(1:ℝ)) x)/(total σ)^(d+1)
    rw [den];exact support
  have im := PhysicalGuardConditional.ideal cop cut m0 p0 ms S' pos
  change (∑'x,raw σ x*(restrict S').indicator (fails cut) x)/
    (∑'x,raw σ x*(restrict S').indicator (fun _=>(1:ℝ)) x)≤_ at im
  rw [integral e S σ (fails cut),den] at im
  exact im

end PhysicalGuardCoordinate
