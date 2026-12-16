module

public import LiteralPublicRootLift
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Astra 6.2. Literal bounded public square search on the actual
monic coefficient word. The checked-root comparison is up to global sign. -/
namespace LiteralPublicSquare
open LiteralPublicOrder LiteralPublicRootLift PublicSquareSeedCounter Polynomial
open scoped BigOperators Polynomial
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000

def derivativeWord (low : Word) : Word :=
  List.ofFn (fun i : Fin low.length => (low++[1]).getD (i.val+1) 0 * ((i.val:ℤ)+1))

theorem derivative_value (low : Word) : value (derivativeWord low)=derivative (modulus low) := by
  have g : value (low++[1])=modulus low := by simp only [value_append,C_1,mul_one,modulus]
  ext i
  rw [coeff_value,coeff_derivative,←g,coeff_value]
  by_cases h : i<low.length
  · have index : i<(derivativeWord low).length := by simpa only [derivativeWord,List.length_ofFn] using h
    rw [List.getD_eq_getElem _ _ index]
    simp only [derivativeWord,List.getElem_ofFn,Nat.cast_add,Nat.cast_one]
  · have length_le : (derivativeWord low).length≤ i := by
      simpa only [derivativeWord,List.length_ofFn] using Nat.le_of_not_gt h
    have append_le : (low++[1]).length≤ i+1 := by simp only [List.length_append,List.length_singleton]; omega
    rw [List.getD_eq_default _ _ length_le,List.getD_eq_default _ _ append_le,zero_mul]

def mass (p : Word) : ℤ := (p.map abs).sum

def bound (low p : Word) : ℤ :=
  let d := low.length
  let r := 1+mass low
  (d:ℤ)*(1+mass p*r^d)*(1+r)^d

def rounds (low p : Word) : ℕ := (bound low p+1).natAbs.size.size

theorem mass_value (p : Word) : mass p=RootHeight.zMass (value p) p.length := by
  have same : List.ofFn (fun i : Fin p.length=> |(value p).coeff i|)=p.map abs := by
    calc
      _ = List.ofFn (abs ∘ fun i : Fin p.length => p[i.val]) := by
        apply congrArg List.ofFn
        funext i
        simp only [Function.comp_apply, coeff_value, List.getD_eq_getElem _ _ i.isLt]
      _ = p.map abs := by rw [← List.map_ofFn, List.ofFn_getElem]
  rw [mass,←same,List.sum_ofFn,RootHeight.zMass]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => |(value p).coeff i|) _

theorem low_mass (low : Word) : mass low=RootHeight.zMass (modulus low) low.length := by
  rw [mass_value,RootHeight.zMass,RootHeight.zMass]
  apply Finset.sum_congr rfl
  intro i hi
  have small : i<low.length := Finset.mem_range.mp hi
  rw [modulus,coeff_add,coeff_X_pow,if_neg (ne_of_lt small),add_zero]

theorem bound_eq (low p : Word) (h : p.length=low.length) :
    bound low p=RootHeight.bound (modulus low) (value p) := by
  unfold bound RootHeight.bound
  rw [modulus_degree]
  dsimp only
  rw [←low_mass,←h,←mass_value]

def targetWord (low p : Word) : Word :=
  let deriv := derivativeWord low
  multiply low (multiply low deriv deriv) p

theorem target_repr (low p : Word) (pos : 0<low.length) :
    inOrder low (targetWord low p)=PublicRootSearch.target (modulus_lead low).2 (value p) := by
  unfold targetWord PublicRootSearch.target
  rw [multiply_order _ _ _ pos,multiply_order _ _ _ pos]
  simp only [inOrder,derivative_value,pow_two,map_mul]

def recoverPrepared (low p : Word) : Option Word :=
  let target := targetWord low p
  PublicSquareSeedCounter.triples low.length (seeds low target (rounds low p))

def recover (low p : Word) : Option Word := recoverPrepared low (reduce low p)

theorem prepared_sound (low p a : Word) (pos : 0<low.length) (out : recoverPrepared low p=some a) :
    a.length=low.length ∧ (inOrder low a)^2=PublicRootSearch.target (modulus_lead low).2 (value p) := by
  obtain ⟨i,j,k,_,_,_,run⟩ := PublicSquareSeedCounter.triples_returns _ _ out
  let w := digits low.length i
  let y := digits low.length j
  let b := digits low.length k
  let target := targetWord low p
  have tlength : target.length=low.length := multiply_length _ _ _ pos
  have run' : seeds low target (rounds low p) w y b=some a := run
  unfold seeds at run'
  split at run'
  · dsimp only at run'
    split at run'
    · rename_i square
      have same : branch low target (rounds low p) w y b=a := Option.some.inj run'
      have repr := word_branch low target w y b pos tlength (digits_length _ _) (digits_length _ _)
        (digits_length _ _) (rounds low p)
      refine ⟨same ▸ repr.1,?_⟩
      have eval := congrArg (inOrder low) square
      change inOrder low (multiply low (branch low target (rounds low p) w y b)
        (branch low target (rounds low p) w y b))=inOrder low target at eval
      rw [multiply_order _ _ _ pos,same,show inOrder low target=_ from target_repr low p pos] at eval
      simpa only [pow_two] using eval
    · cases run'
  · cases run'

theorem prepared_complete (low p : Word) (pos : 0<low.length)
    (deg : 2≤(modulus low).natDegree) (hp : p.length=low.length)
    [Fact (Irreducible (BinaryFieldTargets.bin (modulus low)))]
    (unit : OrderResidues.reduce (modulus low) 2
      (PublicRootSearch.target (modulus_lead low).2 (value p))≠0)
    (genuine : ∃ x : Q low, x^2=PublicRootSearch.target (modulus_lead low).2 (value p)) :
    (recoverPrepared low p).isSome := by
  obtain ⟨s,sq⟩ := genuine
  let target := targetWord low p
  let g := modulus low
  let hg : g.Monic := (modulus_lead low).2
  have rt : inOrder low target = PublicRootSearch.target hg (value p) := target_repr low p pos
  have reduced : PublicRootSearch.reduced hg (AdjoinRoot.mk g (value p))=value p := reduced_poly low p hp
  obtain ⟨a,y,b,valid,hit⟩ := PublicRootSearch.seedFound hg deg (value p) s sq unit
  rw [reduced,←bound_eq low p hp] at hit
  have length : target.length=low.length := multiply_length _ _ _ pos
  let w := fromCode low a
  let yy := fromCode low y
  let bb := fromCode low b
  have ok : checkSeed low target w yy bb=true := by
    apply (check_valid low target pos length a y b).mpr
    rw [rt]
    exact valid
  let r := branch low target (rounds low p) w yy bb
  obtain ⟨_,repr⟩ := word_branch low target w yy bb pos length (code_length _ _) (code_length _ _)
    (code_length _ _) (rounds low p)
  have sr : inOrder low r=s := by
    change inOrder low (branch low target (rounds low p) w yy bb)=_
    rw [repr,rt]
    simp only [w,yy,bb,code_repr]
    exact hit
  have exactCheck : multiply low r r=target := by
    apply word_eq _ _ _ (multiply_length _ _ _ pos) length
    rw [multiply_order _ _ _ pos,sr,rt,←pow_two]
    exact sq
  unfold recoverPrepared
  apply PublicSquareSeedCounter.triples_occurs _ _ (code_length low a) (code_length low y) (code_length low b)
    (code_binary low a) (code_binary low y) (code_binary low b)
  show seeds low target (rounds low p) w yy bb=some r
  simp only [seeds,ok,if_true,show branch low target (rounds low p) w yy bb=r from rfl,exactCheck]

theorem root_sign (low : Word) (binary : Irreducible (BinaryFieldTargets.bin (modulus low)))
    (a b : Q low) (sq : a^2=b^2) : a=b ∨ a= -b := by
  have irreducible : Irreducible (modulus low) :=
    (modulus_lead low).2.irreducible_of_irreducible_map _ _ binary
  letI : IsDomain (Q low) := AdjoinRoot.isDomain_of_prime irreducible.prime
  have zero : (a-b)*(a+b)=0 := by linear_combination sq
  exact (mul_eq_zero.mp zero).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

end LiteralPublicSquare
set_option linter.hashCommand false in
#print axioms LiteralPublicSquare.prepared_complete
set_option linter.hashCommand false in
#print axioms LiteralPublicSquare.root_sign
