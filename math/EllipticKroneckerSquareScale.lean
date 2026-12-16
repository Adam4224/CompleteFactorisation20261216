module

public import EllipticKroneckerRoots

@[expose] public section

/-! Astra 6.2. Multiplying a discriminant by a square unit leaves every
actual root fibre unchanged, also at even moduli. -/

noncomputable section
namespace EllipticKroneckerSquareScale
open EllipticKroneckerRoots
open scoped Classical
set_option maxHeartbeats 4500000

def shift (D : ℤ) (f : ℕ) : ℤ :=
  ((f:ℤ)*parity D-parity (D*(f:ℤ)^2))/2

private theorem squareParity (f : ℤ) : f^2%2=f%2 := by
  rw [pow_two,Int.mul_emod]
  have low := Int.emod_nonneg f (by decide : (2:ℤ)≠0)
  have high := Int.emod_lt_of_pos f (by decide : (0:ℤ)<2)
  interval_cases f%2 <;> decide

theorem parityScale (D : ℤ) (f : ℕ) :
    parity (D*(f:ℤ)^2)=((f:ℤ)*parity D)%2 := by
  unfold parity
  rw [Int.mul_emod D,squareParity,Int.mul_emod (f:ℤ),Int.emod_emod]
  rw [mul_comm]

theorem shiftEq (D : ℤ) (f : ℕ) :
    2*shift D f+parity (D*(f:ℤ)^2)=(f:ℤ)*parity D := by
  have b := parityScale D f
  have even : (2:ℤ)∣(f:ℤ)*parity D-parity (D*(f:ℤ)^2) := by omega
  have eq := Int.ediv_mul_cancel even
  change shift D f*2=(f:ℤ)*parity D-parity (D*(f:ℤ)^2) at eq
  linarith only [eq]

theorem scaledCong {D : ℤ} (disc : D%4=0 ∨ D%4=1) (f : ℕ) :
    D*(f:ℤ)^2%4=0 ∨ D*(f:ℤ)^2%4=1 := by
  have s : ((f:ℤ)^2)%4=0 ∨ ((f:ℤ)^2)%4=1 := by
    rw [pow_two,Int.mul_emod]
    have l := Int.emod_nonneg (f:ℤ) (by decide : (4:ℤ)≠0)
    have h := Int.emod_lt_of_pos (f:ℤ) (by decide : (0:ℤ)<4)
    interval_cases (f:ℤ)%4 <;> decide
  rw [Int.mul_emod D ((f:ℤ)^2)]
  rcases disc with r|r <;> rcases s with q|q <;> rw [r,q] <;> decide

theorem constantShift {D : ℤ} (disc : D%4=0 ∨ D%4=1) (f : ℕ) :
    evaluate (D*(f:ℤ)^2) (shift D f)=(f:ℤ)^2*constant D := by
  have e := eval_identity (scaledCong disc f) (shift D f)
  rw [shiftEq D f] at e
  have d := eval_identity disc 0
  simp only [mul_zero,zero_mul,zero_pow (by decide : (2:ℕ)≠0),zero_add,add_zero] at d
  have h : evaluate D (0:ℤ)=constant D := by simp [evaluate]
  rw [h] at d
  have u : 4*evaluate (D*(f:ℤ)^2) (shift D f)=4*((f:ℤ)^2*constant D) := by
    linear_combination e-(f:ℤ)^2*d
  omega

theorem polynomialScale {D : ℤ} (disc : D%4=0 ∨ D%4=1) (f : ℕ)
    {R : Type*} [CommRing R] (x : R) :
    evaluate (D*(f:ℤ)^2) ((f:R)*x+(shift D f:R))=(f:R)^2*evaluate D x := by
  have e := congrArg (Int.castRingHom R) (shiftEq D f)
  have g := congrArg (Int.castRingHom R) (constantShift disc f)
  simp only [map_add,map_mul,map_pow,map_intCast,map_ofNat,Int.cast_natCast] at e g
  rw [eval_map (Int.castRingHom R) (D*(f:ℤ)^2)] at g
  simp only [Int.coe_castRingHom,Int.cast_natCast] at e g
  unfold evaluate at g ⊢
  linear_combination (f:R)*x*e+g

def fibre {D : ℤ} (disc : D%4=0 ∨ D%4=1) {f n : ℕ} (cop : f.Coprime n) :
    ModRoots D n ≃ ModRoots (D*(f:ℤ)^2) n := by
  have fu : IsUnit (f:ZMod n) := (ZMod.isUnit_iff_coprime f n).mpr cop
  have sq : IsUnit ((f:ZMod n)^2) := fu.pow 2
  let u := fu.unit
  have uval : (u:ZMod n)=f := fu.unit_spec
  let g (x : ZMod n) := (f:ZMod n)*x+(shift D f:ZMod n)
  let h (y : ZMod n) := (↑(u⁻¹):ZMod n)*(y-(shift D f:ZMod n))
  have gh (y : ZMod n) : g (h y)=y := by
    dsimp only [g,h]
    rw [←mul_assoc,←uval,←Units.val_mul,show u*u⁻¹=1 by simp,Units.val_one,one_mul,sub_add_cancel]
  have hg (y : ZMod n) : h (g y)=y := by
    dsimp only [g,h]
    rw [add_sub_cancel_right,←mul_assoc,←uval,←Units.val_mul,show u⁻¹*u=1 by simp,Units.val_one,one_mul]
  refine ⟨fun x=>⟨g x.1,?_⟩,fun y=>⟨h y.1,?_⟩,?_,?_⟩
  · change evaluate (D*(f:ℤ)^2) ((f:ZMod n)*x.1+(shift D f:ZMod n))=0
    rw [polynomialScale disc f,x.2,mul_zero]
  · have v := polynomialScale (R:=ZMod n) disc f (h y.1)
    change evaluate (D*(f:ℤ)^2) (g (h y.1))=_ at v
    rw [gh,y.2] at v
    exact sq.mul_right_inj.mp (v.symm.trans (mul_zero _).symm)
  · intro x
    exact Subtype.ext (hg x.1)
  · intro y
    exact Subtype.ext (gh y.1)

theorem offConductor {D : ℤ} (disc : D%4=0 ∨ D%4=1) {f p : ℕ} (cop : f.Coprime p)
    (k : ℕ) :
    Nat.card (ModRoots (D*(f:ℤ)^2) (p^k))=Nat.card (ModRoots D (p^k)) :=
  Nat.card_congr (fibre disc (cop.pow_right k)).symm

end EllipticKroneckerSquareScale

#print axioms EllipticKroneckerSquareScale.fibre
#print axioms EllipticKroneckerSquareScale.offConductor
