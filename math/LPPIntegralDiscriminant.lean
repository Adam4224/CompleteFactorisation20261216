module

public import LPPIntegralTrace
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! Astra 6.2. The exact discriminant of the integral rank-four basis
of the double quadratic order in LPP II Proposition 7.4. -/
noncomputable section
namespace LPPIntegralDiscriminant
open LPPIntegralTrace LPPQuadraticOrder
open scoped Polynomial Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def fullBasis (p a b : ℤ) : Module.Basis (Fin 4) ℤ (FullOrder p a b) :=
  ((basis a b).smulTower (basis (gen a b) (zMap a b p))).reindex
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)

theorem fullBasisPowers (p a b : ℤ) (i : Fin 4) :
    fullBasis p a b i=rMap p a b ((gen a b)^(i.val/2))*unitRoot p a b^(i.val%2) := by
  rw [fullBasis,Module.Basis.reindex_apply,Module.Basis.smulTower_apply,Algebra.smul_def,powBasis,powBasis] <;> rfl

private theorem productBasisPowers (p a b : ℤ) (i j : Fin 4) :
    fullBasis p a b i*fullBasis p a b j =
      rMap p a b ((gen a b)^(i.val/2+j.val/2))*unitRoot p a b^(i.val%2+j.val%2) := by
  rw [fullBasisPowers,fullBasisPowers,pow_add,pow_add,map_mul]
  ring

private theorem realOne (a b : ℤ) : Algebra.trace ℤ (RealOrder a b) 1=2 := by
  simpa only [map_one,mul_one] using traceConst a b 1

private theorem realRec (a b : ℤ) (k : ℕ) :
    Algebra.trace ℤ (RealOrder a b) ((gen a b)^(k+2)) =
      a*Algebra.trace ℤ (RealOrder a b) ((gen a b)^(k+1))-
        b*Algebra.trace ℤ (RealOrder a b) ((gen a b)^k) := by
  have recEq : (gen a b)^(k+2)=
      zMap a b a*(gen a b)^(k+1)-zMap a b b*(gen a b)^k := by
    rw [pow_add,pow_add,genSq,pow_one]
    ring
  rw [recEq,map_sub,←Algebra.smul_def,←Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

def second (a b : ℤ) : ℤ := a^2-2*b
def third (a b : ℤ) : ℤ := a^3-3*a*b
def fourth (a b : ℤ) : ℤ := a^4-4*a^2*b+2*b^2

private theorem realTwo (a b : ℤ) : Algebra.trace ℤ (RealOrder a b) ((gen a b)^2)=second a b :=
  traceGenSq a b

private theorem realThree (a b : ℤ) : Algebra.trace ℤ (RealOrder a b) ((gen a b)^3)=third a b := by
  change Algebra.trace ℤ (RealOrder a b) ((gen a b)^(1+2))=_
  rw [realRec]
  change a*Algebra.trace ℤ (RealOrder a b) ((gen a b)^2)-
    b*Algebra.trace ℤ (RealOrder a b) ((gen a b)^1)=_
  rw [realTwo,pow_one,traceGen,second,third]
  ring

private theorem realFour (a b : ℤ) : Algebra.trace ℤ (RealOrder a b) ((gen a b)^4)=fourth a b := by
  change Algebra.trace ℤ (RealOrder a b) ((gen a b)^(2+2))=_
  rw [realRec]
  change a*Algebra.trace ℤ (RealOrder a b) ((gen a b)^3)-
    b*Algebra.trace ℤ (RealOrder a b) ((gen a b)^2)=_
  rw [realThree,realTwo,third,second,fourth]
  ring

private def moment (p a b : ℤ) (n k : ℕ) : ℤ :=
  Algebra.trace ℤ (FullOrder p a b) (rMap p a b ((gen a b)^n)*unitRoot p a b^k)

private theorem momentZero (p a b : ℤ) (n : ℕ) :
    moment p a b n 0 =
      2*Algebra.trace ℤ (RealOrder a b) ((gen a b)^n) := by
  rw [moment,traceTower,pow_zero,mul_one,traceConst,two_mul,map_add,two_mul]

private theorem momentOne (p a b : ℤ) (n : ℕ) :
    moment p a b n 1 =
      Algebra.trace ℤ (RealOrder a b) ((gen a b)^(n+1)) := by
  rw [moment,traceTower,←Algebra.smul_def,map_smul,pow_one,unitRoot,traceGen,smul_eq_mul,←pow_succ]

private theorem momentTwo (p a b : ℤ) (n : ℕ) :
    moment p a b n 2 =
      Algebra.trace ℤ (RealOrder a b) ((gen a b)^(n+2))-
        2*p*Algebra.trace ℤ (RealOrder a b) ((gen a b)^n) := by
  rw [moment,traceTower,←Algebra.smul_def,map_smul,smul_eq_mul,unitRoot,traceGenSq,mul_sub,←pow_add,map_sub]
  have term : (gen a b)^n*(2*zMap a b p) = zMap a b (2*p)*(gen a b)^n := by
    simp only [map_mul,map_ofNat]
    ring
  rw [term,←Algebra.smul_def,map_smul,smul_eq_mul]

def momentMatrix (p a b : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, a, 2*a, second a b;
     a, second a b-4*p, second a b, third a b-2*p*a;
     2*a, second a b, 2*second a b, third a b;
     second a b, third a b-2*p*a, third a b, fourth a b-2*p*second a b]

theorem actualMomentMatrix (p a b : ℤ) :
    Algebra.traceMatrix ℤ (fullBasis p a b) = momentMatrix p a b := by
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,productBasisPowers]
  change moment p a b (i.val/2+j.val/2) (i.val%2+j.val%2)=_
  fin_cases i <;> fin_cases j <;>
    norm_num [momentMatrix,momentZero,momentOne,momentTwo,realOne,traceGen,realTwo,realThree,realFour]
  all_goals ring

private theorem skipColumn (j : Fin 4) (i : Fin 3) :
    j.succAbove i = ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] j i := by
  fin_cases i <;> fin_cases j <;> decide

theorem momentDeterminant (p a b : ℤ) :
    (momentMatrix p a b).det = deltaReal a b^2 * deltaFull p a b := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  have three : (3:Fin 4).val=3 := rfl
  norm_num [momentMatrix,Matrix.det_fin_three,skipColumn,three,second,third,fourth,deltaReal,deltaFull]
  ring

theorem actualDiscriminant (p a b : ℤ) :
    Algebra.discr ℤ (fullBasis p a b)=deltaReal a b^2*deltaFull p a b := by
  rw [Algebra.discr_def,actualMomentMatrix,momentDeterminant]

def topMatrix (a b : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 1;
     0, 1, 1, a;
     0, 1, 0, a;
     1, a, a, a^2-b]

private def topMoment (p a b : ℤ) (n k : ℕ) : ℤ :=
  top p a b (rMap p a b ((gen a b)^n)*unitRoot p a b^k)

private theorem topZero (p a b : ℤ) (n : ℕ) : topMoment p a b n 0=0 := by
  rw [topMoment,pow_zero,mul_one,top]
  have coord := coordinateAffine (gen a b) (zMap a b p) ((gen a b)^n) 0 (1:Fin 2)
  simp only [map_zero,zero_mul,add_zero,if_neg (show (1:Fin 2)≠0 by decide)] at coord
  rw [coord,coordinate,map_zero,Finsupp.zero_apply]

private theorem topOne (p a b : ℤ) (n : ℕ) :
    topMoment p a b n 1=coordinate a b ((gen a b)^n) 1 := by
  rw [topMoment,pow_one,top,unitRoot]
  have coord := coordinateAffine (gen a b) (zMap a b p) 0 ((gen a b)^n) (1:Fin 2)
  simp only [map_zero,zero_add,if_neg (show (1:Fin 2)≠0 by decide)] at coord
  rw [coord]

private theorem topTwo (p a b : ℤ) (n : ℕ) :
    topMoment p a b n 2=coordinate a b ((gen a b)^(n+1)) 1 := by
  rw [topMoment,top,unitRoot,genSq]
  have expansion :
      rMap p a b ((gen a b)^n)*
        (rMap p a b (gen a b)*gen (gen a b) (zMap a b p) - rMap p a b (zMap a b p)) =
      rMap p a b (-((gen a b)^n*zMap a b p)) +
        rMap p a b ((gen a b)^(n+1))*gen (gen a b) (zMap a b p) := by
    rw [pow_succ,map_mul,map_neg,map_mul]
    ring
  rw [expansion,coordinateAffine,if_neg (show (1:Fin 2)≠0 by decide)]

private theorem coeffZero (a b : ℤ) : coordinate a b 1 1=0 := by
  simp only [coordinate,←basisZero a b,Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (show (1:Fin 2)≠0 by decide)]

private theorem coeffOne (a b : ℤ) : coordinate a b (gen a b) 1=1 := by
  simp only [coordinate,←basisOne a b,Module.Basis.repr_self,Finsupp.single_eq_same]

private theorem coeffTwo (a b : ℤ) : coordinate a b (gen a b^2) 1=a := by
  have coord := coordinateAffine a b (-b) a (1:Fin 2)
  simp only [map_neg,if_neg (show (1:Fin 2)≠0 by decide)] at coord
  have e : gen a b^2=zMap a b (-b)+zMap a b a*gen a b := by
    rw [genSq,map_neg]
    ring
  rw [e]
  simpa only [map_neg] using coord

private theorem coeffThree (a b : ℤ) : coordinate a b (gen a b^3) 1=a^2-b := by
  have e : gen a b^3=zMap a b (-a*b)+zMap a b (a^2-b)*gen a b := by
    have sq := genSq a b
    rw [show (3:ℕ)=2+1 by decide,pow_succ,genSq]
    simp only [map_mul,map_neg,map_sub,map_pow]
    linear_combination (zMap a b a)*sq
  rw [e,coordinateAffine,if_neg (show (1:Fin 2)≠0 by decide)]

theorem topPairing (p a b : ℤ) (i j : Fin 4) :
    top p a b (fullBasis p a b i*fullBasis p a b j)=topMatrix a b i j := by
  rw [productBasisPowers]
  change topMoment p a b (i.val/2+j.val/2) (i.val%2+j.val%2)=_
  fin_cases i <;> fin_cases j <;>
    norm_num [topMatrix,topZero,topOne,topTwo,coeffZero,coeffOne,coeffTwo,coeffThree]

theorem topPairingUnimodular (a b : ℤ) : (topMatrix a b).det=1 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  have three : (3:Fin 4).val=3 := rfl
  norm_num [topMatrix,Matrix.det_fin_three,skipColumn,three]

theorem actualUnimodular (p a b : ℤ) :
    Matrix.det (fun i j : Fin 4=>top p a b (fullBasis p a b i*fullBasis p a b j))=1 := by
  have matrixEq : (fun i j : Fin 4 => top p a b (fullBasis p a b i * fullBasis p a b j)) =
      topMatrix a b := Matrix.ext (topPairing p a b)
  rw [matrixEq, topPairingUnimodular]

end LPPIntegralDiscriminant
#print axioms LPPIntegralDiscriminant.actualDiscriminant
#print axioms LPPIntegralDiscriminant.actualUnimodular
