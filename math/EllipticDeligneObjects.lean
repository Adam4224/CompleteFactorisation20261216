module

public import EllipticOrdinaryDeligne
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Astra 6.2. Every actual positive integral Frobenius matrix meets the
rank-two ordinary Deligne object conditions. -/
noncomputable section
namespace EllipticDeligneObjects
open EllipticFrobeniusForms EllipticTraceExceptions EllipticOrdinaryTarget
open Polynomial Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

/-- Integral matrix in the literal ordered basis. -/
def entries (A : MatrixTwo) : Matrix (Fin 2) (Fin 2) ℤ := !![A.a,A.b;A.c,A.d]

lemma charpoly (A : MatrixTwo) :
    (entries A).charpoly = X^2-C (EllipticFrobeniusForms.trace A)*X+C (EllipticFrobeniusForms.det A) := by
  rw [Matrix.charpoly,Matrix.det_fin_two,Matrix.charmatrix_apply_eq,Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0:Fin 2)≠1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1:Fin 2)≠0)]
  change (X-C A.a)*(X-C A.d)-(-C A.b)*(-C A.c)=X^2-C (A.a+A.d)*X+C (A.a*A.d-A.b*A.c)
  simp only [map_add,map_sub,_root_.map_mul]
  ring

lemma charpoly_map {K : Type*} [CommRing K] {p t : ℤ} (A : Positive p t) :
    ((entries A.1).map (Int.castRingHom K)).charpoly = X^2-C (t:K)*X+C (p:K) := by
  rw [Matrix.charpoly_map,charpoly,A.2.1,A.2.2.1]
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_X,Polynomial.map_C]
  rfl

/-- The precise ordinary test in Deligne's statement, on the characteristic
polynomial reduced modulo the prime. -/
theorem modOrdinary {p : ℕ} {t : ℤ} (A : Positive p t) (ord : ¬(p:ℤ)∣t) :
    ∃ u : ZMod p,u≠0 ∧ ((entries A.1).map (Int.castRingHom (ZMod p))).charpoly=X*(X-C u) ∧
      ¬(X:(ZMod p)[X])^2∣((entries A.1).map (Int.castRingHom (ZMod p))).charpoly := by
  have u0 : (t:ZMod p)≠0 := fun e=>ord ((ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp e)
  have shape : ((entries A.1).map (Int.castRingHom (ZMod p))).charpoly=X*(X-C (t:ZMod p)) := by
    rw [charpoly_map]
    simp only [Int.cast_natCast,ZMod.natCast_self,C_0,add_zero]
    ring
  refine ⟨t,u0,shape,?_⟩
  rw [shape]
  rintro ⟨B,h⟩
  have e := congrArg (fun f : (ZMod p)[X]=>f.coeff 1) h
  have eq₁ : (X*(X-C (t:ZMod p))).coeff 1= -(t:ZMod p) := by
    rw [show (1:ℕ)=0+1 by decide,coeff_X_mul,coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub]
  have eq₂ : (X^2*B).coeff 1=0 := by
    rw [pow_two,mul_assoc,show (1:ℕ)=0+1 by decide,coeff_X_mul,coeff_X_mul_zero]
  change (X*(X-C (t:ZMod p))).coeff 1=(X^2*B).coeff 1 at e
  rw [eq₁,eq₂,neg_eq_zero] at e
  exact u0 e

/-- The negative discriminant gives an explicit Bezout identity with the
formal derivative, over the rational numbers. -/
lemma rational_separable {p t : ℤ} (A : Positive p t) (neg : t^2-4*p<0) :
    (((entries A.1).map (Int.castRingHom ℚ)).charpoly).Separable := by
  let k : ℚ := 4*(p:ℚ)-(t:ℚ)^2
  have kp : 0<k := by dsimp only [k]; exact_mod_cast (show 0<4*p-t^2 by linarith only [neg])
  let F : ℚ[X] := X^2-C (t:ℚ)*X+C (p:ℚ)
  let P : ℚ[X] := C 2*X-C (t:ℚ)
  have der : derivative F=P := by
    dsimp only [F,P]
    simp only [derivative_add,derivative_sub,derivative_C_mul_X,derivative_X,
      mul_one,derivative_C,add_zero,derivative_X_pow]
    norm_num
  have bezout : C 4*F+(-P)*P=C k := by
    dsimp only [F,P,k]
    simp only [map_sub,_root_.map_mul,map_pow]
    norm_num only [map_ofNat]
    ring
  rw [charpoly_map]
  change IsCoprime F (derivative F)
  rw [der]
  refine ⟨C k⁻¹*C 4,C k⁻¹*(-P),?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,bezout,←C_mul,inv_mul_cancel₀ kp.ne',C_1]

/-- The actual rational endomorphism is semisimple, rather than merely a
formal polynomial with a nonzero discriminant. -/
theorem semisimple {p t : ℤ} (A : Positive p t) (neg : t^2-4*p<0) :
    Module.End.IsSemisimple (Matrix.toLin' ((entries A.1).map (Int.castRingHom ℚ))) := by
  let L := Matrix.toLin' ((entries A.1).map (Int.castRingHom ℚ))
  have h : L.charpoly=((entries A.1).map (Int.castRingHom ℚ)).charpoly := by
    let B := Pi.basisFun ℚ (Fin 2)
    rw [←LinearMap.charpoly_toMatrix L B]
    dsimp only [L,B]
    rw [LinearMap.toMatrix_eq_toMatrix',LinearMap.toMatrix'_toLin']
  have sep : L.charpoly.Separable := h.symm ▸ rational_separable A neg
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero sep.squarefree L.aeval_self_charpoly

/-- The two complex roots are different and both have absolute value
exactly the square root of the field size. -/
theorem complex_weil {p t : ℤ} (A : Positive p t) (neg : t^2-4*p<0) :
    ∃ z w : ℂ,z≠w ∧ ‖z‖=Real.sqrt (p:ℝ) ∧ ‖w‖=Real.sqrt (p:ℝ) ∧
    ((entries A.1).map (Int.castRingHom ℂ)).charpoly=(X-C z)*(X-C w) := by
  have posI : 0<4*p-t^2 := by linarith only [neg]
  have pos : 0<4*(p:ℝ)-(t:ℝ)^2 := by exact_mod_cast posI
  let h:=Real.sqrt (4*(p:ℝ)-(t:ℝ)^2)
  have h0 : 0<h := Real.sqrt_pos.mpr pos
  have h2 : h^2=4*(p:ℝ)-(t:ℝ)^2 := Real.sq_sqrt pos.le
  let z : ℂ := ⟨(t:ℝ)/2,h/2⟩
  let w : ℂ := ⟨(t:ℝ)/2,-h/2⟩
  have sum : z+w=(t:ℂ) := by
    apply Complex.ext
    · change (t:ℝ)/2+(t:ℝ)/2=(t:ℂ).re
      rw [Complex.intCast_re]
      ring
    · change h/2+(-h)/2=(t:ℂ).im
      rw [Complex.intCast_im]
      ring
  have prod : z*w=(p:ℂ) := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.intCast_re]
      dsimp only [z, w]
      nlinarith only [h2]
    · rw [Complex.mul_im, Complex.intCast_im]
      dsimp only [z, w]
      ring
  have ne : z≠w := by
    intro e
    have ds := congrArg Complex.im e
    change h/2=-h/2 at ds
    linarith only [h0,ds]
  have za : ‖z‖=Real.sqrt (p:ℝ) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    congr 1
    change (t:ℝ)/2*((t:ℝ)/2)+h/2*(h/2)=(p:ℝ)
    nlinarith only [h2]
  have wa : ‖w‖=Real.sqrt (p:ℝ) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    congr 1
    change (t:ℝ)/2*((t:ℝ)/2)+(-h)/2*((-h)/2)=(p:ℝ)
    nlinarith only [h2]
  refine ⟨z,w,ne,za,wa,?_⟩
  rw [charpoly_map,←sum,←prod,map_add,_root_.map_mul]
  ring

lemma multiplication (A B : MatrixTwo) : entries (EllipticFrobeniusForms.mul A B)=entries A*entries B := by
  rcases A with ⟨a,b,c,d⟩
  rcases B with ⟨e,f,g,h⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [entries,EllipticFrobeniusForms.mul,Matrix.mul_apply,Fin.sum_univ_two]

lemma scalar_entries (p : ℤ) : entries (EllipticFrobeniusForms.scalar p)=p • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [entries,EllipticFrobeniusForms.scalar,Matrix.one_apply]

/-- The actual integral matrix whose product with Frobenius in either order
is multiplication by the field size. -/
lemma integral_verschiebung {p t : ℤ} (A : Positive p t) :
    entries A.1 * entries (verschiebung t A.1)=p • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
    entries (verschiebung t A.1) * entries A.1=p • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨l,r⟩:=frobeniusV A
  rw [←multiplication,←multiplication,l,r,scalar_entries]
  exact ⟨rfl,rfl⟩

/-- Evaluation of the exact integral Frobenius polynomial at one agrees
with the stated order of the elliptic fibre. -/
lemma atOne {p m : ℕ} (A : Positive (p:ℤ) (EllipticTraceExceptions.trace p m)) :
    (entries A.1).charpoly.eval 1=(m:ℤ) := by
  rw [charpoly,A.2.1,A.2.2.1]
  simp [EllipticTraceExceptions.trace]
  ring

end EllipticDeligneObjects
set_option linter.hashCommand false in
#print axioms EllipticDeligneObjects.modOrdinary
set_option linter.hashCommand false in
#print axioms EllipticDeligneObjects.semisimple
set_option linter.hashCommand false in
#print axioms EllipticDeligneObjects.complex_weil
set_option linter.hashCommand false in
#print axioms EllipticDeligneObjects.integral_verschiebung
