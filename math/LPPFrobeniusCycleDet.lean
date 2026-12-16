module

public import LPPFrobeniusGraph
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Astra 6.2. For the actual permutation matrix of one Frobenius
orbit, the determinant of 1-tF has the two terms 1 and -t^d. -/
noncomputable section
namespace LPPFrobeniusCycleDet
open LPPFrobeniusGraph
open scoped BigOperators
set_option maxHeartbeats 12500000
set_option maxRecDepth 14000

variable {T : Type*} [Fintype T] [DecidableEq T]

def matrix (e : Equiv.Perm T) (t : ℂ) : Matrix T T ℂ :=
  fun i j=>(if i=j then 1 else 0)-t*(if i=e j then 1 else 0)

def term (e : Equiv.Perm T) (t : ℂ) (g : Equiv.Perm T) : ℂ :=
  (Equiv.Perm.sign g:ℤ)* ∏ i,matrix e t (g i) i

theorem iterate_ne_fixed (e g : Equiv.Perm T)
    (h : ∀ i,g i=i∨g i=e i) (x : T) (hx : g x≠x) (n : ℕ) :
    g ((e^n) x)≠(e^n) x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    intro fixed
    have step := (h ((e^n) x)).resolve_left ih
    have same := g.injective (step.trans fixed.symm)
    exact ih (same ▸ fixed)

theorem term_outside (e : Equiv.Perm T)
    (orbit : ∀ x y : T,∃ n : ℕ,(e^n) x=y)
    (t : ℂ) (g : Equiv.Perm T) (one : g≠1) (other : g≠e) : term e t g=0 := by
  classical
  by_contra hn
  have h (i : T) : g i=i∨g i=e i := by
    by_contra! bad
    have z : matrix e t (g i) i=0 := by simp [matrix,bad]
    have H := Finset.prod_eq_zero (f:=fun j=>matrix e t (g j) j) (Finset.mem_univ i) z
    exact hn (by rw [term,H,mul_zero])
  have move : ∃ x : T,g x≠x := by
    by_contra! all
    exact one (Equiv.ext all)
  obtain ⟨x,hx⟩ := move
  apply other
  apply Equiv.ext
  intro y
  obtain ⟨n,rfl⟩ := orbit x y
  exact (h _).resolve_left (iterate_ne_fixed e g h x hx n)

theorem term_one (e : Equiv.Perm T) (noFix : ∀ i : T,e i≠i) (t : ℂ) :
    term e t 1=1 := by
  have v (i : T) : matrix e t i i=1 := by simp [matrix,Ne.symm (noFix i)]
  simp [term,v]

theorem term_cycle [Nonempty T] (e : Equiv.Perm T)
    (orbit : ∀ x y : T,∃ n : ℕ,(e^n) x=y) (noFix : ∀ i : T,e i≠i) (t : ℂ) :
    term e t e= -t^Fintype.card T := by
  obtain ⟨x⟩ := ‹Nonempty T›
  have cyc : e.IsCycle := by
    refine ⟨x,noFix x,fun y _=>?_⟩
    obtain ⟨n,hn⟩ := orbit x y
    exact ⟨(n:ℤ),by simpa only [zpow_natCast] using hn⟩
  have supp : e.support=Finset.univ := Finset.eq_univ_of_forall fun x=>
    Equiv.Perm.mem_support.mpr (noFix x)
  have v (i : T) : matrix e t (e i) i=-t := by simp [matrix,noFix i]
  have s : ((Equiv.Perm.sign e:ℤ):ℂ)= -((-1:ℂ)^Fintype.card T) := by
    rw [cyc.sign,supp,Finset.card_univ]
    simp
  rw [term,s]
  simp only [v,Finset.prod_const,Finset.card_univ]
  rw [neg_mul,←mul_pow]
  simp

theorem det_matrix_of_noFix [Nonempty T] (e : Equiv.Perm T)
    (orbit : ∀ x y : T,∃ n : ℕ,(e^n) x=y) (noFix : ∀ i : T,e i≠i) (t : ℂ) :
    (matrix e t).det=1-t^Fintype.card T := by
  classical
  have v : e≠1 := by
    intro he
    obtain ⟨x⟩ := ‹Nonempty T›
    exact noFix x (congrArg (fun f : Equiv.Perm T=>f x) he)
  rw [Matrix.det_apply']
  change (∑ g : Equiv.Perm T,term e t g)=_
  have only := Finset.sum_subset (f:=term e t)
    (Finset.subset_univ ({1,e}:Finset (Equiv.Perm T))) (by
      intro g _ h
      exact term_outside e orbit t g (fun he=>h (by simp [he])) (fun he=>h (by simp [he])))
  rw [←only,Finset.sum_pair v.symm,term_one _ noFix,term_cycle _ orbit noFix,sub_eq_add_neg]

theorem noFixed_of_nonsingleton (e : Equiv.Perm T)
    (orbit : ∀ x y : T,∃ n : ℕ,(e^n) x=y) (hT : ¬Subsingleton T) :
    ∀ i : T,e i≠i := by
  intro x hx
  have eq (n : ℕ) : (e^n) x=x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,hx]
  have all (y : T) : y=x := by
    obtain ⟨n,hn⟩ := orbit x y
    exact hn.symm.trans (eq n)
  exact hT ⟨fun y z=>(all y).trans (all z).symm⟩

theorem det_matrix [Nonempty T] (e : Equiv.Perm T)
    (orbit : ∀ x y : T,∃ n : ℕ,(e^n) x=y) (t : ℂ) :
    (matrix e t).det=1-t^Fintype.card T := by
  by_cases h : Subsingleton T
  · letI : Subsingleton T := h
    letI : Unique T := uniqueOfSubsingleton (Classical.choice ‹Nonempty T›)
    have eq : e (default:T)=default := Subsingleton.elim _ _
    simp [Matrix.det_unique,matrix,eq]
  · exact det_matrix_of_noFix e orbit (noFixed_of_nonsingleton e orbit h) t

theorem toMatrix (e : Equiv.Perm T) (t : ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ T) (Pi.basisFun ℂ T)
      (1-t • (pullback (K:=ℂ) e)) = (matrix e t).transpose := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change ((1-t • (pullback (K:=ℂ) e)) ((Pi.basisFun ℂ T) j)) i = matrix e t j i
  simp only [LinearMap.sub_apply,Module.End.one_apply,LinearMap.smul_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Pi.basisFun_apply,pullback,LinearMap.coe_mk,AddHom.coe_mk,matrix]
  have single_eq (a b : T) :
      (Pi.single a (1 : ℂ) : T → ℂ) b = (if a = b then 1 else 0) := by
    by_cases hab : a = b
    · subst b
      simp
    · rw [Pi.single_eq_of_ne' hab, if_neg hab]
  simp only [single_eq]

theorem det_cycle [Nonempty T] (e : Equiv.Perm T)
    (orbit : ∀ x y : T,∃ n : ℕ,(e^n) x=y) (t : ℂ) :
    LinearMap.det (1-t • pullback (K:=ℂ) e)=1-t^Fintype.card T := by
  rw [←LinearMap.det_toMatrix (Pi.basisFun ℂ T),toMatrix,Matrix.det_transpose]
  exact det_matrix e orbit t

end LPPFrobeniusCycleDet

set_option linter.hashCommand false in
#print axioms LPPFrobeniusCycleDet.det_cycle
