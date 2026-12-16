module

public import ProbeRootEnumeration
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Astra 6.2. Binary modular powering and the actual gcd used to
isolate and split the probe polynomial's linear factors. -/
noncomputable section
namespace NativeProbeRootsAlgebra

open Polynomial
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000

variable {E : Type*} [Field E]

def binaryPower (g a : E[X]) (e : ℕ) : E[X] :=
  if hz : e=0 then 1 %ₘ g
  else
    have _below : e/2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
    let h := binaryPower g a (e/2)
    if e%2=0 then (h*h) %ₘ g else (h*h*a) %ₘ g
termination_by e

private theorem mk_remainder (g b : E[X]) (gm : g.Monic) :
    AdjoinRoot.mk g (b %ₘ g) = AdjoinRoot.mk g b := by
  rw [← AdjoinRoot.modByMonicHom_mk gm]
  exact AdjoinRoot.mk_leftInverse gm _

theorem binaryPower_quotient (g a : E[X]) (gm : g.Monic) (e : ℕ) :
    AdjoinRoot.mk g (binaryPower g a e) = (AdjoinRoot.mk g a)^e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [binaryPower]
    by_cases z : e=0
    · rw [dif_pos z,mk_remainder g _ gm,z,pow_zero,map_one]
    rw [dif_neg z]
    have _below : e/2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero z) (by decide)
    by_cases even : e%2=0
    · rw [if_pos even,mk_remainder g _ gm,map_mul,ih _ _below,← pow_add]
      congr 1
      omega
    · rw [if_neg even,mk_remainder g _ gm,map_mul,map_mul,ih _ _below,← pow_add,← pow_succ]
      congr 1
      omega

variable {p : ℕ} [Fact p.Prime]

abbrev Frob : (ZMod p)[X] := X^p-X

def linearPart (f : (ZMod p)[X]) : (ZMod p)[X] := EuclideanDomain.gcd f Frob

theorem frobenius_root (r : ZMod p) : IsRoot (Frob (p:=p)) r := by
  change eval r (X^p-X) = 0
  rw [eval_sub,eval_pow,eval_X,ZMod.pow_card,sub_self]

theorem linearPart_roots (f : (ZMod p)[X]) (r : ZMod p) :
    IsRoot (linearPart f) r ↔ IsRoot f r := by
  rw [← dvd_iff_isRoot,linearPart,← dvd_iff_isRoot]
  exact ⟨fun h=>h.trans (EuclideanDomain.gcd_dvd_left _ _),
    fun h=>EuclideanDomain.dvd_gcd h (dvd_iff_isRoot.mpr (frobenius_root r))⟩

theorem linearPart_separable (f : (ZMod p)[X]) : (linearPart f).Separable := by
  have fr : (Frob (p:=p)).Separable := by
    rw [separable_def]
    have dh : derivative (Frob (p:=p)) = -1 := by
      simp only [Frob,derivative_sub,derivative_pow,derivative_X, mul_one,
        ← C_eq_natCast, ZMod.natCast_self, C_0, zero_mul,zero_sub]
    rw [dh]
    exact isCoprime_one_right.neg_right
  exact fr.of_dvd (EuclideanDomain.gcd_dvd_right _ _)

def splitFactor (f a : (ZMod p)[X]) : (ZMod p)[X] :=
  EuclideanDomain.gcd f (a^((p-1)/2)-1)

theorem genuine_split (f a : (ZMod p)[X]) (s t : ZMod p)
    (hs : IsRoot f s) (ht : IsRoot f t)
    (plus : (eval s a)^((p-1)/2) = 1)
    (minus : (eval t a)^((p-1)/2) ≠ 1) :
    splitFactor f a ∣ f ∧ ¬ IsUnit (splitFactor f a) ∧ ¬ f ∣ splitFactor f a := by
  let j := a^((p-1)/2)-(1:(ZMod p)[X])
  have hs' : IsRoot j s := by
    change eval s j=0
    simp only [j,eval_sub,eval_pow,eval_one,plus,sub_self]
  have ht' : ¬ IsRoot j t := by
    change eval t j ≠ 0
    simp only [j, eval_sub, eval_pow, eval_one]
    exact fun h => minus (sub_eq_zero.mp h)
  have div : splitFactor f a ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have divides : X-C s ∣ splitFactor f a :=
    EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr hs) (dvd_iff_isRoot.mpr hs')
  refine ⟨div,fun u=>?_,fun cover=>?_⟩
  · have h := degree_eq_zero_of_isUnit (isUnit_of_dvd_unit divides u)
    rw [degree_X_sub_C] at h
    exact (by decide : (1 : WithBot ℕ) ≠ 0) h
  · apply ht'
    exact dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ht).trans
      (cover.trans (EuclideanDomain.gcd_dvd_right f j)))

end NativeProbeRootsAlgebra
