module

public import PhysicalGuardCRT
public import CompatibleFiniteRoots

@[expose] public section

/-! Astra 6.2. Once the complete coefficient residue is specified,
one failing head residue per tail has small mass under the original
Gaussian, for any finite family of compatible root residues. -/
noncomputable section
namespace PhysicalGuardFibres
open Finset Real PhysicalGuardCRT RootLikelihood ResidueVectorMass
open GaussianFibres BoundedGaussian CoefficientLaw
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
variable {d m p : ℕ} [NeZero p] (cop : m.Coprime p)
variable (cut : (Fin d→ZMod p)→ZMod p)

def joined (v : Fin (d+1)→ZMod m) (t : Fin d→ZMod p) (j : Fin (d+1)) : ZMod (m*p) :=
  lift cop (v j) (@Fin.cons d (fun _=>ZMod p) (cut t) t j)

def bad (S : Finset (Fin (d+1)→ZMod m)) : Finset (Fin (d+1)→ZMod (m*p)) :=
  S.biUnion (fun v=>univ.image (joined cop cut v))

theorem bad_iff (S : Finset (Fin (d+1)→ZMod m)) (x : Fin (d+1)→ℤ) :
    residues (m*p) x∈bad cop cut S ↔ residues m x∈S ∧ (x 0:ZMod p)=cut (fun i=>x i.succ) := by
  constructor
  · intro h
    obtain ⟨v,hv,s⟩:=mem_biUnion.mp h
    obtain ⟨t,_,eq⟩:=mem_image.mp s
    have atIndex (j : Fin (d+1)) : (x j : ZMod m)=v j ∧ (x j : ZMod p)=(@Fin.cons d (fun _=>ZMod p) (cut t) t j) := (spec cop (x j) (v j) (@Fin.cons d (fun _=>ZMod p) (cut t) t j)).mp (congrFun eq.symm j)
    have coarse : residues m x=v := funext (fun j=>(atIndex j).1)
    have fine : (fun i : Fin d=>(x i.succ:ZMod p))=t := funext (fun i=>(atIndex i.succ).2)
    exact ⟨coarse ▸ hv,by rw [fine];exact (atIndex 0).2⟩
  · rintro ⟨mem,head⟩
    refine mem_biUnion.mpr ⟨residues m x,mem,mem_image.mpr ⟨(fun i : Fin d=>(x i.succ:ZMod p)),mem_univ _,?_⟩⟩
    funext j
    symm
    apply (spec ..).mpr
    refine ⟨rfl,?_⟩
    exact Fin.cases head (fun _=>rfl) j

theorem atom_bound (m0 : 0<m) (p0 : 0<p) {σ : ℝ} (ms : (m:ℝ)≤σ)
    (v : Fin (d+1)→ZMod m) :
    ∑t : Fin d→ZMod p,∏j,part σ (joined cop cut v t j)≤
      (6*(1/(p:ℝ)+(m:ℝ)/σ))*∏j,part σ (v j) := by
  have sp : 1≤σ := (Nat.one_le_cast.mpr m0).trans ms
  let c:=6*(1/(p:ℝ)+(m:ℝ)/σ)
  let row (t : Fin d→ZMod p) := ∏i : Fin d,part σ (lift cop (v i.succ) (t i))
  have tail : ∑t,row t=∏i : Fin d,part σ (v i.succ) := by
    have s:=sum_prod_piFinset (univ : Finset (ZMod p)) (fun (i : Fin d) (b : ZMod p)=>part σ (lift cop (v i.succ) b))
    simpa only [Fintype.piFinset_univ, marginal cop sp] using s
  simp only [Fin.prod_univ_succ]
  calc
    _ ≤ ∑t : Fin d→ZMod p,(c*part σ (v 0))*row t := by
      apply sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_right (weighted cop m0 p0 ms (v 0) (cut t))
        (prod_nonneg (fun i _=>tsum_nonneg (fun _=>(exp_pos _).le)))
    _ = _ := by rw [←mul_sum,tail];ring

end PhysicalGuardFibres
