module

public import LiteralPublicOrder
public import NativeRetainedField
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Astra 6.2. Expand the actual selected word multiplicities and
produce both integral inputs to the public square search. -/
namespace LiteralPhysicalFieldData
open LiteralPublicOrder NativeInitializedField NativeRetainedField
open MainInternalRequestLoop (Atom)
open Polynomial Finset
open scoped BigOperators Polynomial
set_option maxHeartbeats 5500000

variable {N n : ℕ} (P : Proposal N n)

def low : Word :=
  List.ofFn (fun i : Fin (n+2)=>P.form i.castSucc * P.A^(n+1-i.val))

theorem width : (low P).length=n+2 := List.length_ofFn

theorem modulus_eq : modulus (low P)=P.g := by
  have d : P.g.natDegree=n+2 := (NativeAdjoinedField.sameDegree _).trans P.degree
  ext i
  have width := width P
  rw [modulus,coeff_add,coeff_value,coeff_X_pow,width]
  rcases lt_trichotomy i (n+2) with h|h|h
  · rw [if_neg (ne_of_lt h),add_zero,
      List.getD_eq_get (low P) 0 ⟨i,by simpa only [width] using h⟩]
    change (low P).get ⟨i,by simpa only [width] using h⟩=_
    have co := integralNormalization_coeff_ne_natDegree (p:=P.f) (i:=i)
      (by rw [P.degree]; exact ne_of_lt h)
    change _=P.f.integralNormalization.coeff i
    rw [co,P.degree,P.leading]
    have same := NativeSampledPolynomial.coeff_at P.form (⟨i,by omega⟩ : Fin (n+3))
    change P.f.coeff i=P.form ⟨i,by omega⟩ at same
    rw [same]
    simp only [low,List.get_ofFn]
    rfl
  · subst i
    rw [List.getD_eq_default _ _ width.le,if_pos rfl,zero_add,←d]
    exact (P.input.monic.coeff_natDegree).symm
  · rw [List.getD_eq_default _ _ (width.trans_le h.le),if_neg (ne_of_gt h),add_zero,
      coeff_eq_zero_of_natDegree_lt (d.trans_lt h)]

def atomWord (A : ℤ) (a : Atom) : Word := [A*(a.point.1:ℤ),-(a.point.2:ℤ)]

theorem atom_value (A : ℤ) (a : Atom) :
    value (atomWord A a)=SignedCertificates.atom A (a.point.1:ℤ) (a.point.2:ℤ) := by
  simp only [atomWord,value,SignedCertificates.atom,mul_zero,add_zero,map_neg]
  ring

def copies (rs : PrivateWordProduct.Records) : List Atom :=
  (rs.map (fun record=>(record.2.map (fun a=>List.replicate record.1.2 a)).flatten)).flatten

theorem copies_prod {R : Type*} [CommMonoid R] (val : Atom→R) (rs : PrivateWordProduct.Records) :
    ((copies rs).map val).prod=∏ i : RecordIndex rs, val (recordAtom rs i) ^ recordMultiplicity rs i := by
  rw [← Finset.univ_sigma_univ,Finset.prod_sigma]
  simp only [copies,List.map_flatten,List.prod_flatten,List.map_map,Function.comp_apply]
  rw [←Fin.prod_univ_fun_getElem]
  apply Finset.prod_congr rfl
  intro k _
  change (((((rs.get k).2.map fun a => List.replicate (rs.get k).1.2 a).flatten)).map val).prod = _
  simp only [List.map_flatten,List.prod_flatten,List.map_map,Function.comp_apply,List.map_replicate,List.prod_replicate]
  rw [←Fin.prod_univ_fun_getElem]
  simp only [Function.comp_apply,List.map_replicate,List.prod_replicate,recordAtom,recordMultiplicity,List.get_eq_getElem]

def product (low : Word) (args : List Word) : Word :=
  args.foldl (multiply low) (initial low.length 1)

theorem fold_width (low : Word) (pos : 0<low.length) (args : List Word) (head : Word)
    (hlen : head.length=low.length) :
    (args.foldl (multiply low) head).length=low.length := by
  induction args generalizing head with
  | nil => exact hlen
  | cons a _ ih =>
    exact ih _ (multiply_length _ _ _ pos)

theorem product_width (low : Word) (pos : 0<low.length) (args : List Word) :
    (product low args).length=low.length := fold_width low pos args _ (initial_length _ _)

theorem fold_repr (low : Word) (pos : 0<low.length) (args : List Word) (head : Word) :
    inOrder low (args.foldl (multiply low) head)=inOrder low head*(args.map (inOrder low)).prod := by
  induction args generalizing head with
  | nil => simp
  | cons a _ ih =>
    rw [List.foldl_cons,ih,multiply_order _ _ _ pos,List.map_cons,List.prod_cons,mul_assoc]

theorem product_repr (low : Word) (pos : 0<low.length) (args : List Word) :
    inOrder low (product low args)=(args.map (inOrder low)).prod := by
  rw [product,fold_repr low pos, inOrder,initial_value pos,C_1,map_one,one_mul]

def products (rs : PrivateWordProduct.Records) : Word × Word :=
  let atoms := copies rs
  let low := low P
  (product low (atoms.map (fun a=>scale P.A (atomWord P.A a))),
    product low (atoms.map (fun _=>initial low.length P.A)))

theorem product_first (rs : PrivateWordProduct.Records) :
    inOrder (low P) (products P rs).1 =
      ∏ i : RecordIndex rs, (AdjoinRoot.mk (modulus (low P))
        (C P.A * SignedCertificates.atom P.A ((recordAtom rs i).point.1:ℤ)
          ((recordAtom rs i).point.2:ℤ))) ^ recordMultiplicity rs i := by
  have pos : 0<(low P).length := by rw [width]; omega
  change inOrder (low P) (product (low P) _) = _
  rw [product_repr _ pos]
  simp only [List.map_map,Function.comp_apply,inOrder,value_scale,atom_value]
  rw [copies_prod]
  simp only [Function.comp_apply,inOrder,value_scale,atom_value,initial_value pos]

theorem product_second (rs : PrivateWordProduct.Records) :
    inOrder (low P) (products P rs).2 =
      ∏ i : RecordIndex rs, (AdjoinRoot.mk (modulus (low P)) (C P.A)) ^ recordMultiplicity rs i := by
  have pos : 0<(low P).length := by rw [width]; omega
  change inOrder (low P) (product (low P) _) = _
  rw [product_repr _ pos]
  simp only [List.map_map,Function.comp_apply,inOrder,initial_value pos]
  rw [copies_prod]
  simp only [Function.comp_apply,inOrder,value_scale,atom_value,initial_value pos]

end LiteralPhysicalFieldData
set_option linter.hashCommand false in
#print axioms LiteralPhysicalFieldData.modulus_eq
set_option linter.hashCommand false in
#print axioms LiteralPhysicalFieldData.product_first
