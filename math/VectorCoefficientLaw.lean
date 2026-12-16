module

public import FiniteGaussianRoot
public import CoefficientLaw
public import FibreWeights
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! Astra 6.2. The sequential ideal-coordinate experiment integrates
the same normalized weight as the physical coefficient-vector fibre. -/
noncomputable section
namespace VectorCoefficientLaw
open Real Finset GaussianFibres BoundedGaussian RootLikelihood SamplerTransfer CoefficientLaw
open scoped BigOperators Classical

def listed {n : ℕ} (c : Fin n→ℤ) := List.ofFn (fun j => some (c j))

set_option maxHeartbeats 750000 in
theorem integrate {s : ℝ} (sp : 1≤s) (d : ℕ) (f : List (Option ℤ)→ℝ) (hf : ∀z,0≤f z ∧ f z≤1) :
    vector (ideal s) d f*(total s)^d=∑'c : Fin d→ℤ,raw s c*f (listed c) := by
  have T : 0<total s := (by linarith only [sp] : 0<s/3).trans_le (coarseTotal sp).1
  have val {n : ℕ} (g : List (Option ℤ)→ℝ) (h : ∀z,0≤g z ∧ g z≤1) :
      Summable (fun c : Fin n→ℤ => raw s c*g (listed c)) :=
    boundedMul (CoefficientLaw.summable sp) (fun _ => (exp_pos _).le) _ (fun c => by rw [abs_of_nonneg (h _).1];exact (h _).2)
  induction d generalizing f with
  | zero =>
    let c₀ : Fin 0→ℤ := fun j => j.elim0
    rw [tsum_eq_single c₀ (fun c ne => (ne (funext (fun j => j.elim0))).elim)]
    simp [vector,factor,listed]
  | succ d ih =>
    let e := (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).symm
    let F := fun q : ℤ×(Fin d→ℤ) => gaussian s q.1*(raw s q.2*f (some q.1::listed q.2))
    have equal (c : Fin (d+1)→ℤ) : raw s c*f (listed c)=F (e c) := by
      have split : e c=(c 0,fun i => c i.succ) := rfl
      rw [split]
      simp only [F,List.ofFn_succ,listed,factor,Fin.prod_univ_succ]
      ring
    have sf : Summable F := e.summable_iff.mp ((val (n:=d+1) f hf).congr equal)
    rw [tsum_congr equal,e.tsum_eq F,sf.tsum_prod]
    change ((∑'z : ℤ,gaussian s z*vector (ideal s) d (fun xs => f (some z::xs)))/total s)*(total s)^(d+1)=_
    rw [pow_succ,show ∀a : ℝ,a/total s*(total s^d*total s)=a*total s^d by intro a;field_simp [T.ne'] <;> ring,←tsum_mul_right]
    apply tsum_congr
    intro z
    rw [mul_assoc,ih (fun xs : List (Option ℤ) => f (some z::xs)) (fun xs => hf (some z::xs)),←tsum_mul_left]

theorem normalization {s : ℝ} (sp : 1≤s) (d : ℕ) : (∑'c : Fin d→ℤ,raw s c)=(total s)^d := by
  have all (n : ℕ) : vector (ideal s) n (fun _ => 1)=1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (∑'z : ℤ,gaussian s z*vector (ideal s) n (fun _ => 1))/total s=1
      rw [ih];simp only [mul_one];exact div_self (by linarith only [(coarseTotal sp).1,sp] : total s≠0)
  simpa only [all,one_mul,mul_one] using (integrate sp d (fun _ => 1) (fun _ => by norm_num)).symm

theorem physical {s : ℝ} (sp : 1≤s) (d : ℕ) (f : List (Option ℤ)→ℝ) (hf : ∀z,0≤f z ∧ f z≤1) :
    vector (ideal s) d f=FibreWeights.mean (raw (k:=d) s) (fun c => f (listed c)) := by
  rw [FibreWeights.mean,normalization sp d]
  apply (eq_div_iff (pow_ne_zero _ (by linarith only [(coarseTotal sp).1,sp] : total s≠0))).mpr
  exact integrate sp d f hf

end VectorCoefficientLaw
#print axioms VectorCoefficientLaw.physical
