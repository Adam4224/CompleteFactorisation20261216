module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.CharP.Subring
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

/-! Astra 6.2. The nilpotent lifting step (5.7) of LPP II, with the
actual intersection of the images in the reduced quotient of a
finite ring of prime-power characteristic. -/
noncomputable section
namespace LPPReducedIntersection
open scoped BigOperators
set_option maxHeartbeats 11000000
set_option maxRecDepth 15000

variable {A : Type*} [CommRing A]

/-- A Frobenius step raises the precision by one power of an ideal
containing the rational prime, even in mixed characteristic. -/
theorem primeStep (I : Ideal A) {p k : ℕ} (prime : p.Prime) (kp : 0<k)
    (pI : (p:A)∈I) {x y : A} (h : x-y∈I^k) : x^p-y^p∈I^(k+1) := by
  let d := x-y
  have xd : x=d+y := by dsimp only [d]; ring
  rw [xd,add_pow,Finset.sum_range_succ']
  have yterm : d^0*y^(p-0)*(p.choose 0:A)=y^p := by simp
  rw [yterm,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i hi
  have hp : i<p := Finset.mem_range.mp hi
  by_cases ep : i+1=p
  · rw [ep,Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one]
    have w : k+1≤k*p := by
      have e := Nat.mul_le_mul_left k prime.two_le
      omega
    exact (Ideal.pow_le_pow_right w) (by
      rw [pow_mul]
      exact Ideal.pow_mem_pow h p)
  · have lt : i+1<p := by omega
    obtain ⟨c,hc⟩ := prime.dvd_choose_self (by omega : i+1≠0) lt
    have pd : d*(p:A)∈I^(k+1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul h pI
    rw [hc,Nat.cast_mul]
    have split : d^(i+1)*y^(p-(i+1))*((p:A)*(c:A)) =
        (d^i*y^(p-(i+1))*(c:A))*(d*(p:A)) := by rw [pow_succ]; ring
    rw [split]
    exact (I^(k+1)).mul_mem_left _ pd

theorem powersAgree (I : Ideal A) {p m : ℕ} (prime : p.Prime) (pI : (p:A)∈I)
    (nil : I^m=⊥) {x y : A} (h : x-y∈I) :
    x^(p^m)=y^(p^m) := by
  have all (n : ℕ) : x^(p^n)-y^(p^n)∈I^(n+1) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ p n,pow_mul,pow_mul]
      exact primeStep I prime (Nat.succ_pos n) pI ih
  have z := Ideal.pow_le_pow_right (Nat.le_succ m) (all m)
  rw [nil,Ideal.mem_bot] at z
  exact sub_eq_zero.mp z

abbrev Reduced (A : Type*) [CommRing A] := A ⧸ nilradical A

abbrev reduction : A→+*Reduced A := Ideal.Quotient.mk (nilradical A)

instance reduced (A : Type*) [CommRing A] : IsReduced (Reduced A) := by
  refine ⟨?_⟩
  intro a h
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨n,hn⟩ := h
  rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem] at hn
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_radical_of_pow_mem hn

theorem finite_nilradical [Finite A] : ∃ m : ℕ,(nilradical A)^m=⊥ := by
  haveI : IsNoetherianRing A := isNoetherian_of_finite A A
  have gen : (⊥ : Ideal A).radical.FG := IsNoetherian.noetherian _
  obtain ⟨m,hm⟩ := Ideal.exists_radical_pow_le_of_fg (⊥ : Ideal A) gen
  exact ⟨m,le_antisymm hm bot_le⟩

theorem map_intersection [Finite A] {p a : ℕ}
    (prime : p.Prime) (charZero : ((p^a:ℕ):A)=0) (B C : Subring A) :
    (B⊓C).map (reduction (A:=A)) = B.map reduction ⊓ C.map reduction := by
  let q := reduction (A:=A)
  refine le_antisymm ?_ ?_
  · rintro z ⟨v,hv,hz⟩
    exact ⟨⟨v,hv.1,hz⟩,⟨v,hv.2,hz⟩⟩
  rintro z ⟨⟨b,hb,hbz⟩,⟨c,hc,hcz⟩⟩
  let D := (B⊓C).map q
  cases subsingleton_or_nontrivial (Reduced A) with
  | inl inst =>
    exact ⟨0,(B⊓C).zero_mem,Subsingleton.elim _ _⟩
  | inr inst =>
    letI : Fact p.Prime := ⟨prime⟩
    have pN : (p:A)∈nilradical A := by
      apply mem_nilradical.mpr
      exact ⟨a,by simpa only [Nat.cast_pow] using charZero⟩
    have p0 : (p:Reduced A)=0 := by
      rw [← map_natCast q]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr pN
    letI : CharP (Reduced A) p := (CharP.ringChar_of_prime_eq_zero prime p0) ▸ inferInstance
    letI : Finite (Reduced A) := Finite.of_surjective q Ideal.Quotient.mk_surjective
    letI : Fintype D := Fintype.ofFinite _
    obtain ⟨m,hm⟩ := finite_nilradical (A:=A)
    have bd : b-c∈nilradical A := Ideal.Quotient.eq.mp (hbz.trans hcz.symm)
    have eq := powersAgree (nilradical A) prime pN hm bd
    have zpow : z^(p^m)∈D := by
      refine ⟨b^(p^m),⟨B.pow_mem hb _,?_⟩,?_⟩
      · rw [eq]
        exact C.pow_mem hc _
      · rw [map_pow,hbz]
    have hInj := iterateFrobenius_inj (Reduced A) p m
    let f : D→D := fun y=>⟨(y:Reduced A)^(p^m),D.pow_mem y.property _⟩
    have inj : Function.Injective f := fun _ _ e=>Subtype.ext (hInj (congrArg Subtype.val e))
    have onto : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩).surjective
    obtain ⟨y,hy⟩ := onto ⟨_,zpow⟩
    have e : (y:Reduced A)=z := hInj (congrArg Subtype.val hy)
    exact e ▸ y.property

end LPPReducedIntersection

set_option linter.hashCommand false in
#print axioms LPPReducedIntersection.map_intersection
