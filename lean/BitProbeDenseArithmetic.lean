module

public import NativeProbeOperationalRoots
public import BitCantorDenseDivision
public import BitScreenArithmeticEuclid

@[expose] public section

/-! Astra 6.2. Dense modular power, Euclid and exact monic splitting.
Polynomial values occur only in the comparison proofs. -/
namespace BitProbeDenseArithmetic

open Polynomial BitCantorDenseCoefficients
open BitCantorDenseDegree (degree_eq lc lc_eq zero zero_eq trim trim_eq)
open BitCantorDenseDivision (divMod div_eq mod_eq)
open scoped Polynomial
set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

abbrev Word {p : ℕ} := List (ZMod p)
variable {p : ℕ} [Fact p.Prime]

def monic (a : Word (p:=p)) : Word (p:=p) :=
  trim (scale (BitScreenArithmetic.inverseMeter (lc a)).1 a)

theorem monic_coeff (a : Word (p:=p)) :
    poly (monic a)=poly a*C (poly a).leadingCoeff⁻¹ := by
  rw [monic,trim_eq,scale_eq,BitScreenArithmetic.inverse_value (Fact.out : p.Prime).pos,lc_eq,mul_comm]

theorem monic_value (a : Word (p:=p)) : poly (monic a)=normalize (poly a) := by
  rw [monic_coeff]
  by_cases az : poly a=0
  · simp only [az,zero_mul,normalize_zero]
  · rw [normalize_apply,coe_normUnit_of_ne_zero az]

def rem (a b : Word (p:=p)) : Word (p:=p) := trim (divMod a (monic b)).2

theorem rem_value (a b : Word (p:=p)) : poly (rem a b)=poly a%poly b := by
  rw [rem,trim_eq,mod_eq,monic_coeff,Polynomial.mod_def]

def gcdLoop : ℕ→Word (p:=p)→Word (p:=p)→Word (p:=p)
  | 0,_,b=>b
  | n+1,a,b=>if zero a then b else gcdLoop n (rem b a) a

theorem gcdLoop_value (n : ℕ) (a b : Word (p:=p)) (fit : (poly a).degree<n) :
    poly (gcdLoop n a b)=EuclideanDomain.gcd (poly a) (poly b) := by
  induction n generalizing a b with
  | zero =>
    have az : poly a=0 := by
      by_contra nz
      rw [degree_eq_natDegree nz] at fit
      exact (Nat.not_lt_zero _) (WithBot.coe_lt_coe.mp fit)
    simp [gcdLoop,az]
  | succ n ih =>
    by_cases az : poly a=0
    · simp [gcdLoop,(zero_eq a).mpr az,az]
    · have reject : ¬zero a=true := fun z=>az ((zero_eq a).mp z)
      have drop : (poly (rem b a)).degree<(poly a).degree := by
        rw [rem_value]
        exact EuclideanDomain.mod_lt _ az
      have cap : (poly a).degree≤n := by
        rw [degree_eq_natDegree az] at fit ⊢
        exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp fit))
      rw [gcdLoop,if_neg reject,ih _ _ (drop.trans_le cap),rem_value]
      exact (EuclideanDomain.gcd_val _ _).symm

private theorem length_degree (a : Word (p:=p)) : (poly a).degree<a.length := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  simp only [coeff_eq, BitCantorDenseCoefficients.coeff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hi, Option.getD_none]

def gcd (a b : Word (p:=p)) : Word (p:=p) := gcdLoop a.length a b

theorem gcd_value (a b : Word (p:=p)) : poly (gcd a b)=EuclideanDomain.gcd (poly a) (poly b) :=
  gcdLoop_value _ _ _ (length_degree a)

def residue (a g : Word (p:=p)) : Word (p:=p) := trim (divMod a g).2

theorem residue_value (a g : Word (p:=p)) : poly (residue a g)=poly a %ₘ poly g := by
  rw [residue,trim_eq,mod_eq]

def power (g a : Word (p:=p)) (e : ℕ) : Word (p:=p) :=
  if hz : e=0 then residue [1] g
  else
    have _below : e/2<e := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
    let h := power g a (e/2)
    if e%2=0 then residue (mul h h) g else residue (mul (mul h h) a) g
termination_by e

private theorem one_value : poly ([1] : Word (p:=p))=1 := by simp [poly]

private theorem X_value : poly ([0,1] : Word (p:=p))=X := by simp [poly]

theorem power_value (g a : Word (p:=p)) (e : ℕ) :
    poly (power g a e)=NativeProbeRootsAlgebra.binaryPower (poly g) (poly a) e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [power,NativeProbeRootsAlgebra.binaryPower]
    by_cases z : e=0
    · simp only [dif_pos z,residue_value,one_value]
    · have below : e/2<e := Nat.div_lt_self (Nat.pos_of_ne_zero z) (by decide)
      by_cases even : e%2=0
      · simp only [dif_neg z,if_pos even,residue_value,mul_eq,ih _ below]
      · simp only [dif_neg z,if_neg even,residue_value,mul_eq,ih _ below]

def start (g : Word (p:=p)) : Word (p:=p) := monic (gcd g (sub (power g [0,1] p) [0,1]))

theorem start_value (g : Word (p:=p)) : poly (start g)=NativeProbeSplitCore.linearStart (poly g) := by
  simp only [start,monic_value,gcd_value,sub_eq,power_value,X_value,NativeProbeSplitCore.linearStart]

def split (g a : Word (p:=p)) : Option (Word (p:=p)×Word (p:=p)) :=
  let l := monic (gcd g (sub (power g a ((p-1)/2)) [1]))
  if 0<BitCantorDenseDegree.degree l ∧ BitCantorDenseDegree.degree l<BitCantorDenseDegree.degree g then
    some (l,trim (divMod g l).1) else none

theorem split_value (g a : Word (p:=p)) :
    (split g a).map (fun (q,r)=>(poly q,poly r))=NativeProbeSplitCore.step (poly g) (poly a) := by
  let l := monic (gcd g (sub (power g a ((p-1)/2)) [1]))
  have value : poly l=NativeProbeSplitCore.firstFactor (poly g) (poly a) := by
    simp only [l,monic_value,gcd_value,sub_eq,power_value,one_value,NativeProbeSplitCore.firstFactor]
  unfold split NativeProbeSplitCore.step
  change (if 0<BitCantorDenseDegree.degree l ∧ BitCantorDenseDegree.degree l<BitCantorDenseDegree.degree g then
    some (l,trim (divMod g l).1) else none).map _ = _
  simp only [degree_eq,←value]
  by_cases valid : 0<(poly l).natDegree ∧ (poly l).natDegree<(poly g).natDegree
  · rw [if_pos valid,if_pos valid]
    change some (poly l,poly (trim (divMod g l).1))=some (poly l,poly g /ₘ poly l)
    rw [trim_eq,div_eq]
  · simp only [if_neg valid,Option.map]

end BitProbeDenseArithmetic

set_option linter.hashCommand false in
#print axioms BitProbeDenseArithmetic.gcd_value
set_option linter.hashCommand false in
#print axioms BitProbeDenseArithmetic.split_value
