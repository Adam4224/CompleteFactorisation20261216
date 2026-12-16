module

public import LPPFrobeniusGraph
public import LPPConductorSpectral
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! Astra 6.2. A finite-order linear endomorphism supplies an actual
multiset of unit-circle roots and the exact reciprocal determinant
factor used in LPP II Theorem 5.6. -/
noncomputable section
namespace LPPFrobeniusSpectrum
open scoped BigOperators Polynomial
open Polynomial
set_option maxHeartbeats 9500000
set_option maxRecDepth 15000

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem eval_matrix (M : Matrix n n ℂ) (z : ℂ) :
    M.charpoly.eval z = (z • (1:Matrix n n ℂ)-M).det := by
  rw [Matrix.charpoly,←Polynomial.coe_evalRingHom,RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.charmatrix_apply]
  · simp [Matrix.charmatrix_apply_ne _ _ _ h,Matrix.one_apply_ne h]

theorem eigen (M : Matrix n n ℂ) {z : ℂ} (root : M.charpoly.IsRoot z) :
    ∃ v : n→ℂ,v≠0 ∧ Matrix.toLin' M v=z • v := by
  let S : Matrix n n ℂ := z • (1:Matrix n n ℂ)-M
  have det0 : S.det=0 := (eval_matrix M z).symm.trans root
  have det0' : LinearMap.det (Matrix.toLin' S)=0 := by
    rwa [LinearMap.det_toLin']
  have h := LinearMap.bot_lt_ker_of_det_eq_zero det0'
  obtain ⟨v,hv,hv0⟩ := SetLike.exists_of_lt h
  have kv := LinearMap.mem_ker.mp hv
  have nz : v≠0 := fun eq=>hv0 (by rw [eq]; exact Submodule.zero_mem _)
  refine ⟨v,nz,?_⟩
  dsimp only [S] at kv
  rw [map_sub,map_smul,Matrix.toLin'_one,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply] at kv
  exact (sub_eq_zero.mp kv).symm

theorem roots_unit (M : Matrix n n ℂ) {k : ℕ} (kp : 0<k) (period : M^k=1)
    {z : ℂ} (root : z∈M.charpoly.roots) : ‖z‖=1 := by
  have hr := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp root
  obtain ⟨v,v0,e⟩ := eigen M hr
  let T : Module.End ℂ (n→ℂ) := Matrix.toLin' M
  have he : T.HasEigenvector z v := ⟨Module.End.mem_eigenspace_iff.mpr e,v0⟩
  have hk := he.pow_apply k
  have one : T^k=1 := by
    change (Matrix.toLinAlgEquiv' M)^k=1
    rw [←map_pow,period,map_one]
  rw [one,Module.End.one_apply] at hk
  have hz : (1:ℂ)=z^k := by
    apply smul_left_injective ℂ v0
    simpa only [one_smul] using hk
  exact Complex.norm_eq_one_of_pow_eq_one hz.symm kp.ne'

theorem rootCard (M : Matrix n n ℂ) : Multiset.card (M.charpoly.roots)=Fintype.card n := by
  simpa only [Polynomial.map_id,Matrix.charpoly_natDegree_eq_dim] using
    (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm

theorem exactFactor (M : Matrix n n ℂ) {t : ℂ} (t0 : t≠0) :
    ((1:Matrix n n ℂ)-t • M).det=(M.charpoly.roots.map (fun z=>1-t*z)).prod := by
  have em : t • (t⁻¹ • (1:Matrix n n ℂ)-M)=(1:Matrix n n ℂ)-t • M := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ t0,one_smul]
  have evaluate : M.charpoly.eval t⁻¹ =
      (M.charpoly.roots.map (fun z=>t⁻¹-z)).prod :=
    (IsAlgClosed.splits M.charpoly).eval_eq_prod_roots_of_monic M.charpoly_monic t⁻¹
  rw [←em,Matrix.det_smul,←eval_matrix,evaluate,←rootCard M]
  generalize M.charpoly.roots=w
  induction' w using Multiset.induction_on with z w ih
  · simp
  rw [Multiset.card_cons,pow_succ,Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,
    Multiset.prod_cons,←ih]
  have e : t*(t⁻¹-z)=1-t*z := by rw [mul_sub,mul_inv_cancel₀ t0]
  rw [←e]
  ring


theorem graphFactor {E L R : Type*} [Fintype E]
    (G : LPPFrobeniusGraph.Incidence E L R) (F : LPPFrobeniusGraph.Automorphism G) :
    ∃ w : Multiset ℂ,
      Multiset.card w=Module.finrank ℂ
        ((E→ℂ) ⧸ LinearMap.range (LPPFrobeniusGraph.difference (K:=ℂ) G)) ∧
      (∀ z∈w,‖z‖=1) ∧
      ∀ (t : ℂ) (_ : t≠0),
        LinearMap.det (1-t • LPPFrobeniusGraph.action (K:=ℂ) F)=
          (w.map fun z=>1-t*z).prod := by
  let V := ((E→ℂ) ⧸ LinearMap.range (LPPFrobeniusGraph.difference (K:=ℂ) G))
  let T : Module.End ℂ V := LPPFrobeniusGraph.action (K:=ℂ) F
  let B := Module.finBasis ℂ V
  let E := LinearMap.toMatrixAlgEquiv B
  let M := E T
  obtain ⟨k,hk,period⟩ := LPPFrobeniusGraph.finiteOrder (K:=ℂ) F
  have mpow : M^k=1 := by
    change (E T)^k=1
    rw [←map_pow,show T^k=1 from period,map_one]
  refine ⟨M.charpoly.roots,?_,fun _=>roots_unit M hk mpow,?_⟩
  · rw [rootCard,Fintype.card_fin]
  · intro t t0
    change LinearMap.det (1-t • T) = _
    have det : (E (1-t • T)).det=LinearMap.det (1-t • T) := LinearMap.det_toMatrix B _
    rw [←det,map_sub,map_one,map_smul]
    exact exactFactor M t0


theorem endFactor {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) {k : ℕ} (kp : 0<k) (period : T^k=1) :
    ∃ w : Multiset ℂ, Multiset.card w=Module.finrank ℂ V ∧
      (∀ z∈w,‖z‖=1) ∧
      ∀ (t : ℂ) (_ : t≠0), LinearMap.det (1-t • T)=(w.map fun z=>1-t*z).prod := by
  let B := Module.finBasis ℂ V
  let E := LinearMap.toMatrixAlgEquiv B
  let M := E T
  have mpow : M^k=1 := by
    change (E T)^k=1
    rw [←map_pow,period,map_one]
  refine ⟨M.charpoly.roots,?_,fun _=>roots_unit M kp mpow,?_⟩
  · rw [rootCard,Fintype.card_fin]
  · intro t t0
    have det : (E (1-t • T)).det=LinearMap.det (1-t • T) := LinearMap.det_toMatrix B _
    rw [←det,map_sub,map_one,map_smul]
    exact exactFactor M t0

theorem permutation_nonzero {X : Type*} [Fintype X] (e : Equiv.Perm X) {q : ℕ} (prime : q.Prime) :
    LinearMap.det (1-(1/(q:ℂ)) • LPPFrobeniusGraph.pullback (K:=ℂ) e)≠0 := by
  let T := LPPFrobeniusGraph.pullback (K:=ℂ) e
  let k := orderOf e
  have p : T^k=1 := by
    dsimp only [T,k]
    rw [LPPFrobeniusGraph.pullback_pow]
    rw [pow_orderOf_eq_one]
    rfl
  obtain ⟨w,_,unit,h⟩ := endFactor T (orderOf_pos e) p
  have q0 : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr prime.ne_zero
  have z := h (1/(q:ℂ)) (one_div_ne_zero q0)
  change LinearMap.det (1-(1/(q:ℂ)) • T)≠0
  rw [z]
  intro zero
  have upper : ‖(w.map fun z : ℂ=>1-(1/(q:ℂ))*z).prod‖=0 := by rw [zero,norm_zero]
  have eq : (fun z : ℂ=>1-(1/(q:ℂ))*z)=(fun z=>1-z/(q:ℂ)) := by
    funext z
    ring
  rw [eq] at upper
  have low := LPPConductorSpectral.spectral_factor prime w unit
  change (1-1/(q:ℝ))^(Multiset.card w)≤‖(w.map fun z : ℂ=>1-z/(q:ℂ)).prod‖ at low
  rw [upper] at low
  have q1 : (1:ℝ)<q := by exact_mod_cast prime.one_lt
  have frac : (1:ℝ)/q<1 := (div_lt_one (by linarith)).mpr q1
  exact (not_le_of_gt (pow_pos (sub_pos.mpr frac) _)) low

end LPPFrobeniusSpectrum

set_option linter.hashCommand false in
#print axioms LPPFrobeniusSpectrum.roots_unit
set_option linter.hashCommand false in
#print axioms LPPFrobeniusSpectrum.exactFactor

set_option linter.hashCommand false in
#print axioms LPPFrobeniusSpectrum.graphFactor

set_option linter.hashCommand false in
#print axioms LPPFrobeniusSpectrum.permutation_nonzero
