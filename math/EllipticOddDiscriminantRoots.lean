module

public import EllipticKroneckerRoots
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section

/-! Astra 6.2. The actual discriminant roots at every odd prime and
odd prime power can be treated as square roots without changing counts. -/

noncomputable section
namespace EllipticOddDiscriminantRoots
open EllipticKroneckerRoots
open scoped Classical
set_option maxHeartbeats 4500000

def SquareRoots (D : ℤ) (n : ℕ) := {b : ZMod n // b^2=(D:ZMod n)}

theorem evalRing (D : ℤ) (disc : D%4=0 ∨ D%4=1)
    {R : Type*} [CommRing R] (x : R) :
    4*evaluate D x=(2*x+(parity D:R))^2-(D:R) := by
  have atZero := congrArg (Int.castRingHom R) (eval_identity disc 0)
  simp only [map_mul,map_sub,map_pow,map_add,map_zero,map_ofNat,zero_mul,zero_pow (by decide : (2:ℕ)≠0),
    zero_add] at atZero
  change 4*(x^2+(parity D:R)*x+(constant D:R))=_
  have e : 4*(constant D:R)=(parity D:R)^2-(D:R) := by
    convert atZero using 1 <;> simp [evaluate]
  linear_combination e

def squareEquiv {D : ℤ} (disc : D%4=0 ∨ D%4=1) {n : ℕ} (odd : Nat.Coprime 2 n) :
    ModRoots D n ≃ SquareRoots D n := by
  have two : IsUnit (2:ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr odd
  have four : IsUnit (4:ZMod n) := by
    have e : (2:ZMod n)*(2:ZMod n)=4 := by norm_num
    rw [←e]
    exact two.mul two
  let U := two.unit
  have uval : (U:ZMod n)=2 := two.unit_spec
  have trans (b : ZMod n) : (U⁻¹: (ZMod n)ˣ).val*(2*b)=b := by
    rw [←uval,←mul_assoc,←Units.val_mul,show U⁻¹*U=1 by simp,Units.val_one,one_mul]
  let e (x : ZMod n) := 2*x+(parity D:ZMod n)
  let back (b : ZMod n) := (↑(U⁻¹):ZMod n)*(b-(parity D:ZMod n))
  have left (a : ZMod n) : back (e a)=a := by
    dsimp only [back,e]
    rw [add_sub_cancel_right]
    exact trans a
  have right (b : ZMod n) : e (back b)=b := by
    dsimp only [back,e]
    rw [←mul_assoc,←uval,←Units.val_mul,show U*U⁻¹=1 by simp,Units.val_one,one_mul,sub_add_cancel]
  have identity (x : ZMod n) : 4*evaluate D x=e x^2-(D:ZMod n) := evalRing D disc x
  refine ⟨fun x=>⟨e x.1,?_⟩,fun b=>⟨back b.1,?_⟩,?_ ,?_⟩
  · apply sub_eq_zero.mp
    rw [←identity,x.2,mul_zero]
  · have h := identity (back b.1)
    rw [right,b.2,sub_self] at h
    exact four.mul_right_inj.mp (h.trans (mul_zero _).symm)
  · intro x
    exact Subtype.ext (left x.1)
  · intro b
    exact Subtype.ext (right b.1)

theorem primeRootCard (p : ℕ) [Fact p.Prime] (p2 : p≠2) (D : ℤ) :
    Nat.card (SquareRoots D p)=
      if (D:ZMod p)=0 then 1 else if IsSquare (D:ZMod p) then 2 else 0 := by
  by_cases z : (D:ZMod p)=0
  · rw [if_pos z]
    let E : SquareRoots D p ≃ Unit :=
      ⟨fun _=>(),fun _=>⟨0,by simp [z]⟩,
        fun r=>Subtype.ext (by
          have h := (show r.1^2=(D:ZMod p) from r.2).trans z
          exact (sq_eq_zero_iff.mp h).symm),fun _=>rfl⟩
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_unit]
  by_cases s : IsSquare (D:ZMod p)
  · rw [if_neg z,if_pos s]
    obtain ⟨a,ha⟩ := s
    have a0 : a≠0 := by intro h; apply z; simp [ha,h]
    have no : a≠ -a := by
      intro same
      have two : (2:ZMod p)≠0 := by
        intro u
        have v := (ZMod.natCast_eq_zero_iff 2 p).mp u
        rcases (Nat.dvd_prime Nat.prime_two).mp v with h|h
        · exact (Fact.out : p.Prime).ne_one h
        · exact p2 h
      apply a0
      have h : (2:ZMod p)*a=0 := by linear_combination same
      exact (mul_eq_zero.mp h).resolve_left two
    let E : SquareRoots D p ≃ Bool :=
      ⟨fun r=>if r.1=a then true else false,
        fun t=>if t then ⟨a,by rw [ha,pow_two]⟩ else ⟨-a,by rw [ha,neg_sq,pow_two]⟩,
        by
          intro r
          have hi : r.val^2=a^2 := by rw [r.2,ha,pow_two]
          have hh := sq_eq_sq_iff_eq_or_eq_neg.mp hi
          rcases hh with h|h
          · simp [h]; exact Subtype.ext h.symm
          · have nr : r.1≠a := fun h0=>no (h0.symm.trans h)
            simp [nr]; exact Subtype.ext h.symm,
        by intro t; cases t <;> simp [no.symm]⟩
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_bool]
  · rw [if_neg z,if_neg s]
    letI : IsEmpty (SquareRoots D p) := ⟨fun b=>s ⟨b.1,by simpa only [pow_two] using b.2.symm⟩⟩
    letI : Fintype (SquareRoots D p) := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]

end EllipticOddDiscriminantRoots

#print axioms EllipticOddDiscriminantRoots.squareEquiv
#print axioms EllipticOddDiscriminantRoots.primeRootCard
