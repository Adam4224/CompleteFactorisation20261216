module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Discriminant
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Integral quadratic power bases and their trace duals.
These calculations apply directly to the two adjunctions of LPP II §7. -/
noncomputable section
namespace LPPQuadraticOrder
open Module
open Polynomial
open scoped Polynomial Matrix

variable {A : Type*} [CommRing A] [Nontrivial A]

def equation (a b : A) : A[X] := X^2-C a*X+C b

theorem equationDegree (a b : A) : (equation a b).natDegree=2 := by
  have hi : (C a*X : A[X]).natDegree≤1 := (natDegree_C_mul_le _ _).trans (by simp)
  have distinct : (C a*X : A[X]).natDegree<(X^2:A[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  have dsub : (X^2-C a*X:A[X]).natDegree=2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt distinct]
    simp
  rw [equation,natDegree_add_eq_left_of_natDegree_lt (by rw [dsub,natDegree_C];decide),dsub]

theorem equationMonic (a b : A) : (equation a b).Monic := by
  change (equation a b).leadingCoeff=1
  rw [leadingCoeff,equationDegree,equation,coeff_add,coeff_sub,coeff_X_pow,if_pos rfl,
    coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le a X).trans_lt (by simp)),
    coeff_eq_zero_of_natDegree_lt (by simp : (C b).natDegree<2),sub_zero,add_zero]

abbrev Order (a b : A) := AdjoinRoot (equation a b)

def gen (a b : A) : Order a b := AdjoinRoot.root _

def basis (a b : A) : Basis (Fin 2) A (Order a b) :=
  (AdjoinRoot.powerBasis' (equationMonic a b)).basis.reindex
    (finCongr (equationDegree a b))

theorem powBasis (a b : A) (i : Fin 2) : basis a b i=(gen a b)^i.val := by
  rw [basis,Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

@[simp] theorem basisZero (a b : A) : basis a b 0=1 := by simp only [powBasis,Fin.val_zero,pow_zero]

@[simp] theorem basisOne (a b : A) : basis a b 1=gen a b := by simp [powBasis]

theorem genSq (a b : A) : (gen a b)^2=algebraMap A (Order a b) a * gen a b-
    algebraMap A (Order a b) b := by
  have e : aeval (gen a b) (equation a b)=0 := by
    change aeval (AdjoinRoot.root (equation a b)) (equation a b)=0
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  simp only [equation,map_pow,map_add,map_sub,map_mul,aeval_X,aeval_C] at e
  linear_combination e

theorem genNontrivial (a b : A) : Nontrivial (Order a b) :=
  ⟨⟨1,0,by simpa only [basisZero] using (basis a b).ne_zero 0⟩⟩

theorem traceConst (a b u : A) :
    Algebra.trace A (Order a b) (algebraMap A (Order a b) u)=2*u := by
  rw [Algebra.trace_algebraMap_of_basis (basis a b),Fintype.card_fin,two_nsmul,two_mul]

theorem traceGen (a b : A) : Algebra.trace A (Order a b) (gen a b)=a := by
  rw [Algebra.trace_eq_matrix_trace (basis a b),Matrix.trace,Fin.sum_univ_two]
  simp only [Matrix.diag,Algebra.leftMulMatrix_eq_repr_mul,basisZero,basisOne,mul_one,←pow_two,genSq]
  have zeroCoord : (basis a b).repr (gen a b) 0=0 := by
    rw [←basisOne a b,Basis.repr_self,Finsupp.single_eq_of_ne (by decide : (0:Fin 2)≠1)]
  have oneCoord : (basis a b).repr (gen a b) 1=1 := by
    rw [←basisOne a b,Basis.repr_self,Finsupp.single_eq_same]
  have constCoord : (basis a b).repr (algebraMap A (Order a b) b) 1=0 := by
    have constEq : algebraMap A (Order a b) b=b • basis a b 0 := by
      rw [basisZero,Algebra.smul_def,mul_one]
    rw [constEq,LinearEquiv.map_smul,Basis.repr_self,Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (by decide : (1:Fin 2)≠0),smul_zero]
  rw [zeroCoord,map_sub,Finsupp.sub_apply,←Algebra.smul_def,LinearEquiv.map_smul,
    Finsupp.smul_apply,oneCoord,constCoord,smul_eq_mul,mul_one,sub_zero,zero_add]

theorem affineTrace (a b u v : A) :
    Algebra.trace A (Order a b)
      (algebraMap A (Order a b) u+algebraMap A (Order a b) v*gen a b)=2*u+a*v := by
  rw [map_add,traceConst,←Algebra.smul_def,map_smul,traceGen,smul_eq_mul,mul_comm v]

theorem traceGenSq (a b : A) : Algebra.trace A (Order a b) ((gen a b)^2)=a^2-2*b := by
  rw [genSq,map_sub,←Algebra.smul_def,map_smul,traceGen,traceConst,smul_eq_mul,pow_two]

theorem traceDiscriminant (a b : A) : Algebra.discr A (basis a b)=a^2-4*b := by
  have t : Algebra.trace A (Order a b) 1=2 := by
    simpa only [map_one,mul_one] using traceConst a b 1
  rw [Algebra.discr_def,Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,basisZero,basisOne,one_mul,mul_one,←pow_two,
    traceGen,traceGenSq]
  rw [one_pow,t]
  ring

theorem traceTop (a b u v : A) :
    Algebra.trace A (Order a b)
      (((2:Order a b)*gen a b-algebraMap A (Order a b) a)*
        (algebraMap A (Order a b) u+algebraMap A (Order a b) v*gen a b)) =
      (a^2-4*b)*v := by
  let m := algebraMap A (Order a b)
  let s := gen a b
  have sq : s^2=m a*s-m b := genSq a b
  have e : ((2:Order a b)*s-m a)*(m u+m v*s) =
      m (-a*u-2*b*v)+m (2*u+a*v)*s := by
    simp only [map_sub,map_neg,map_add,map_mul,map_ofNat]
    linear_combination (2*(m v))*sq
  change Algebra.trace A (Order a b) (((2:Order a b)*s-m a)*(m u+m v*s))=_
  rw [e]
  change Algebra.trace A (Order a b) (algebraMap A (Order a b) _+
    algebraMap A (Order a b) _*gen a b)=_
  rw [affineTrace]
  ring

def coordinate (a b : A) (x : Order a b) (i : Fin 2) : A := (basis a b).repr x i

theorem coordinateAffine (a b u v : A) (i : Fin 2) :
    coordinate a b (algebraMap A (Order a b) u+algebraMap A (Order a b) v*gen a b) i =
      if i=0 then u else v := by
  have rep : algebraMap A (Order a b) u+algebraMap A (Order a b) v*gen a b =
      u • basis a b 0+v • basis a b 1 := by
    rw [basisZero,basisOne,Algebra.smul_def,Algebra.smul_def,mul_one]
  rw [rep]
  simp only [coordinate,map_add,LinearEquiv.map_smul,Finsupp.add_apply,Finsupp.smul_apply,Basis.repr_self]
  fin_cases i <;> simp

theorem coordinateExpand (a b : A) (x : Order a b) :
    algebraMap A (Order a b) (coordinate a b x 0)+
      algebraMap A (Order a b) (coordinate a b x 1)*gen a b=x := by
  have e := (basis a b).sum_repr x
  rw [Fin.sum_univ_two,basisZero,basisOne,Algebra.smul_def,Algebra.smul_def,mul_one] at e
  exact e

theorem traceAny (a b : A) (x : Order a b) :
    Algebra.trace A (Order a b) x=2*coordinate a b x 0+a*coordinate a b x 1 := by
  convert affineTrace a b (coordinate a b x 0) (coordinate a b x 1) using 1
  rw [coordinateExpand]

def gap (a b : A) : Order a b := 2*gen a b-algebraMap A (Order a b) a

theorem gapSquared (a b : A) : (gap a b)^2=algebraMap A (Order a b) (a^2-4*b) := by
  have sq := genSq a b
  simp only [gap,map_sub,map_pow,map_mul,map_ofNat]
  linear_combination 4*sq

theorem traceGapAny (a b : A) (x : Order a b) :
    Algebra.trace A (Order a b) (gap a b*x)=(a^2-4*b)*coordinate a b x 1 := by
  unfold gap
  convert traceTop a b (coordinate a b x 0) (coordinate a b x 1) using 1
  rw [coordinateExpand]

theorem normAffine (a b u v : A) :
    Algebra.norm A (algebraMap A (Order a b) u+
        algebraMap A (Order a b) v*gen a b)=u^2+a*u*v+b*v^2 := by
  let m := algebraMap A (Order a b)
  let x : Order a b := m u + m v*gen a b
  have x1 : x*gen a b=m (-b*v)+m (u+a*v)*gen a b := by
    have e := genSq a b
    dsimp only [x,m]
    simp only [map_neg,map_mul,map_add]
    linear_combination (algebraMap A (Order a b) v)*e
  change Algebra.norm A x=_
  rw [Algebra.norm_eq_matrix_det (basis a b),Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul,basisZero,basisOne,mul_one]
  change coordinate a b x 0*coordinate a b (x*gen a b) 1-
    coordinate a b (x*gen a b) 0*coordinate a b x 1=_
  rw [x1]
  simp only [x, m, coordinateAffine, eq_self, if_true,
    if_neg (show (1 : Fin 2) ≠ 0 by decide)] <;> ring

end LPPQuadraticOrder
#print axioms LPPQuadraticOrder.genSq
#print axioms LPPQuadraticOrder.traceDiscriminant
#print axioms LPPQuadraticOrder.traceTop
#print axioms LPPQuadraticOrder.normAffine
