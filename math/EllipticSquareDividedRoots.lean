module

public import EllipticOddDiscriminantRoots

@[expose] public section

/-! Astra 6.2. An exact fibre count for square congruences with a square
factor of the modulus. It accounts for the new free digits at every conductor
prime without a relative asymptotic. -/

noncomputable section
namespace EllipticSquareDividedRoots
open EllipticOddDiscriminantRoots
open scoped Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 8500

private theorem divSquare {a y : ℕ} (h : a^2∣y^2) : a∣y :=
  (Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp h

theorem splitDigits {a q : ℕ} [NeZero a] [NeZero q] (u : ℕ) (v : u<q*a) :
    ((u%q:ZMod q).val,((u/q:ℕ):ZMod a).val)=(u%q,u/q) := by
  have h : u%q<q := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))
  have t : u/q<a := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm q a] using v)
  exact Prod.ext (ZMod.val_natCast_of_lt h) (ZMod.val_natCast_of_lt t)

theorem decompose {a q : ℕ} [NeZero a] [NeZero q] {D : ℤ}
    (b : SquareRoots ((a:ℤ)^2*D) (a^2*q)) :
    a∣b.1.val ∧ b.1.val/a<q*a ∧
      (q:ℤ)∣((b.1.val/a:ℕ):ℤ)^2-D := by
  have a0 : 0<a := Nat.pos_of_ne_zero (NeZero.ne a)
  have q0 : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  letI : NeZero (a^2*q) := ⟨Nat.mul_ne_zero (pow_ne_zero _ a0.ne') q0.ne'⟩
  have v0 : ((a^2*q:ℕ):ℤ)∣(b.1.val:ℤ)^2-(a:ℤ)^2*D := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val,b.2]
    push_cast
    ring
  have v : (a:ℤ)^2∣(b.1.val:ℤ)^2-(a:ℤ)^2*D := by
    have st : (a:ℤ)^2∣((a^2*q:ℕ):ℤ) := by push_cast; exact dvd_mul_right _ _
    exact st.trans v0
  have vs := dvd_add v (dvd_mul_right ((a:ℤ)^2) D)
  have vs' : (a:ℤ)^2∣(b.1.val:ℤ)^2 := by
    rw [sub_add_cancel] at vs
    exact vs
  have na : a^2∣b.1.val^2 := by exact_mod_cast vs'
  have bdiv : a∣b.1.val := divSquare na
  have d := Nat.div_mul_cancel bdiv
  have lt0 := ZMod.val_lt b.1
  have range : b.1.val/a<q*a := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a)
    rw [d]
    simpa only [pow_two,mul_comm q a,mul_assoc] using lt0
  have dv : (q:ℤ)∣((b.1.val/a:ℕ):ℤ)^2-D := by
    have v1 : ((((b.1.val/a:ℕ):ℤ)*a):ℤ)=(b.1.val:ℤ) := by exact_mod_cast d
    rw [←v1,Nat.cast_mul,Nat.cast_pow] at v0
    obtain ⟨w,h⟩ := v0
    have ca : (a:ℤ)^2≠0 := pow_ne_zero _ (by exact_mod_cast a0.ne')
    exact ⟨w,mul_left_cancel₀ ca (by linear_combination h)⟩
  exact ⟨bdiv,range,dv⟩

theorem reducedRoot {a q : ℕ} [NeZero a] [NeZero q] {D : ℤ}
    (b : SquareRoots ((a:ℤ)^2*D) (a^2*q)) : ((b.1.val/a:ℕ):ZMod q)^2=(D:ZMod q) := by
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (decompose b).2.2
  rw [Int.cast_sub,Int.cast_pow,Int.cast_natCast] at eq
  exact sub_eq_zero.mp eq

def reunite {a q : ℕ} [NeZero q] {D : ℤ} (w : SquareRoots D q) (j : ZMod a) :
    SquareRoots ((a:ℤ)^2*D) (a^2*q) := by
  let u := w.1.val+q*j.val
  refine ⟨((a*u:ℕ):ZMod (a^2*q)),?_⟩
  have e : (u:ZMod q)=w.1 := by
    dsimp only [u]
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]
  have old : (q:ℤ)∣(u:ℤ)^2-D := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [e,w.2,sub_self]
  have full : ((a^2*q:ℕ):ℤ)∣((a*u:ℕ):ℤ)^2-(a:ℤ)^2*D := by
    obtain ⟨k,h⟩ := old
    refine ⟨k,?_⟩
    push_cast
    linear_combination (a:ℤ)^2*h
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (a^2*q)).mpr full
  push_cast at eq
  simpa only [Nat.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast] using sub_eq_zero.mp eq

theorem reuniteVal {a q : ℕ} [NeZero a] [NeZero q] {D : ℤ}
    (w : SquareRoots D q) (j : ZMod a) :
    (reunite w j).1.val=a*(w.1.val+q*j.val) := by
  apply ZMod.val_natCast_of_lt
  have ql := ZMod.val_lt w.1
  have al := ZMod.val_lt j
  have xx := Nat.mul_le_mul_left q (show j.val+1≤a from al)
  rw [Nat.mul_add,mul_one] at xx
  have h : w.1.val+q*j.val<q*a := by omega
  have p := Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero (NeZero.ne a))
  simpa only [pow_two,mul_comm q a,←mul_assoc] using p

def shiftSquare {a q : ℕ} [NeZero a] [NeZero q] (D : ℤ) :
    SquareRoots ((a:ℤ)^2*D) (a^2*q) ≃ SquareRoots D q × ZMod a where
  toFun b := ⟨⟨_,reducedRoot b⟩,((b.1.val/a/q:ℕ):ZMod a)⟩
  invFun w := reunite w.1 w.2
  left_inv b := by
    apply Subtype.ext
    have d := decompose b
    have g := splitDigits (a:=a) (q:=q) (b.1.val/a) d.2.1
    have wv : (((b.1.val/a:ℕ):ZMod q).val)=b.1.val/a%q := ZMod.val_natCast q (b.1.val/a)
    have jv : ((b.1.val/a/q:ℕ):ZMod a).val=b.1.val/a/q := congrArg Prod.snd g
    change ((a*(((b.1.val/a:ℕ):ZMod q).val+
      q*((b.1.val/a/q:ℕ):ZMod a).val):ℕ):ZMod (a^2*q))=b.1
    rw [wv,jv,Nat.mod_add_div]
    have eq : a*(b.1.val/a)=b.1.val := by simpa only [mul_comm] using Nat.div_mul_cancel d.1
    exact (congrArg (fun n : ℕ=>(n:ZMod (a^2*q))) eq).trans (ZMod.natCast_zmod_val b.1)
  right_inv w := by
    have v := reuniteVal w.1 w.2
    have a0 := Nat.pos_of_ne_zero (NeZero.ne a)
    have apl : (reunite w.1 w.2).1.val/a=w.1.1.val+q*w.2.val := by
      rw [v,Nat.mul_div_cancel_left _ a0]
    apply Prod.ext
    · apply Subtype.ext
      change (((reunite w.1 w.2).1.val/a:ℕ):ZMod q)=w.1.1
      rw [apl,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]
    · change (((reunite w.1 w.2).1.val/a/q:ℕ):ZMod a)=w.2
      rw [apl,Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne q)),
        Nat.div_eq_of_lt (ZMod.val_lt w.1.1),zero_add,ZMod.natCast_zmod_val]

theorem shiftCard {a q : ℕ} [NeZero a] [NeZero q] (D : ℤ) :
    Nat.card (SquareRoots ((a:ℤ)^2*D) (a^2*q))=Nat.card (SquareRoots D q)*a := by
  rw [Nat.card_congr (shiftSquare D),Nat.card_prod,Nat.card_eq_fintype_card (α:=ZMod a),ZMod.card]

end EllipticSquareDividedRoots

#print axioms EllipticSquareDividedRoots.shiftCard
