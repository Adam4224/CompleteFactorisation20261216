module

public import EllipticCharacterCRT
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

@[expose] public section

/-! Astra 6.2. Explicit actual Jacobi characters, their primitive
conductors, and the three small two-adic characters in Mathlib. -/

noncomputable section
namespace EllipticJacobiCharacter
open CharacterPhases EllipticCharacterCRT ZMod
open scoped Classical
set_option maxHeartbeats 6300000
set_option maxRecDepth 9500

def fromInt {n : ℕ} (χ : DirichletCharacter ℤ n) : Character n where
  toFun a := (χ a:ℂ)
  map_one' := by change (χ 1:ℂ)=1; rw [map_one]; norm_num
  map_mul' a b := by
    change (χ (a*b):ℂ)=(χ a:ℂ)*(χ b:ℂ)
    rw [map_mul,Int.cast_mul]
  map_nonunit' a h := by change (χ a:ℂ)=0; rw [χ.map_nonunit h,Int.cast_zero]

theorem intEval {n : ℕ} [NeZero n] (x : ℤ) :
    jacobiSym ((((x:ZMod n)).val:ℕ):ℤ) n=jacobiSym x n := by
  rw [ZMod.val_intCast,←jacobiSym.mod_left]

def integral (n : ℕ) [NeZero n] : DirichletCharacter ℤ n where
  toFun x := jacobiSym (x.val:ℤ) n
  map_one' := by
    change jacobiSym (((1:ZMod n).val:ℕ):ℤ) n=1
    rw [←Int.cast_one (R:=ZMod n),intEval,jacobiSym.one_left]
  map_mul' a b := by
    change jacobiSym ((a*b).val:ℤ) n=jacobiSym (a.val:ℤ) n*jacobiSym (b.val:ℤ) n
    have p : (((a.val:ℤ)*(b.val:ℤ):ℤ):ZMod n)=a*b := by
      rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [←p,intEval,jacobiSym.mul_left]
  map_nonunit' x hn := by
    change jacobiSym (x.val:ℤ) n=0
    apply jacobiSym.eq_zero_iff_not_coprime.mpr
    have no : ¬x.val.Coprime n := by
      intro c
      have h := (ZMod.isUnit_iff_coprime x.val n).mpr c
      rw [ZMod.natCast_zmod_val] at h
      exact hn h
    exact no

def jacobiCharacter (n : ℕ) [NeZero n] : Character n := fromInt (integral n)

theorem atInt (n : ℕ) [NeZero n] (x : ℤ) :
    jacobiCharacter n (x:ZMod n)=(jacobiSym x n:ℂ) := by
  change (jacobiSym ((((x:ZMod n)).val:ℕ):ℤ) n:ℂ)=_
  rw [intEval]

theorem atNat (n : ℕ) [NeZero n] (x : ℕ) :
    jacobiCharacter n (x:ZMod n)=(jacobiSym (x:ℤ) n:ℂ) := by
  simpa only [Int.cast_natCast] using atInt n (x:ℤ)

theorem primitiveFromWitness {n : ℕ} [NeZero n] (χ : Character n)
    (witness : ∀ d : ℕ,d∣n → d<n →
      ∃ u : (ZMod n)ˣ,(u.1.val:ZMod d)=1 ∧ χ u.1≠1) :
    DirichletCharacter.IsPrimitive χ := by
  have div := χ.conductor_dvd_level
  have be := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) div
  by_contra neq
  have lt : χ.conductor<n := lt_of_le_of_ne be neq
  obtain ⟨u,one,diff⟩ := witness χ.conductor div lt
  exact diff (factorValue χ.factorsThrough_conductor u one)

private theorem jacobiOneMod {a : ℕ} (v : ℕ) (one : (v:ZMod a)=1) :
    jacobiSym (v:ℤ) a=1 := by
  have eq := (ZMod.intCast_eq_intCast_iff' (v:ℤ) 1 a).mp (by simpa only [Int.cast_natCast,Int.cast_one] using one)
  rw [jacobiSym.mod_left' eq,jacobiSym.one_left]

private theorem witnessOddPrime {p a d : ℕ} (pr : p.Prime) (p2 : p≠2) (a0 : 0<a)
    (cop : p.Coprime a) (dvd : d∣a) :
    ∃ u : (ZMod (p*a))ˣ,(u.1.val:ZMod d)=1 ∧ jacobiSym (u.1.val:ℤ) (p*a)= -1 := by
  letI : Fact p.Prime := ⟨pr⟩
  letI : NeZero a := ⟨a0.ne'⟩
  have pp : ringChar (ZMod p)≠2 := by simpa only [ZMod.ringChar_zmod_n] using p2
  obtain ⟨r,rEq⟩ := quadraticChar_exists_neg_one pp
  have r0 : r≠0 := by
    intro e
    rw [e,quadraticChar_zero] at rEq
    omega
  let R := (Ne.isUnit r0).unit
  let u := crtUnit cop R 1
  have uP : (u.1.val:ZMod p)=r := (crtValues cop R 1).1.trans (Ne.isUnit r0).unit_spec
  have uA : (u.1.val:ZMod a)=1 := (crtValues cop R 1).2
  refine ⟨u,natCastDown dvd _ uA,?_⟩
  rw [jacobiSym.mul_right' _ pr.ne_zero a0.ne',jacobiOneMod _ uA,mul_one,
    ←jacobiSym.legendreSym.to_jacobiSym]
  change quadraticChar (ZMod p) ((u.1.val:ℤ):ZMod p)= -1
  rw [Int.cast_natCast,uP,rEq]

theorem jacobiPrimitive (n : ℕ) [NeZero n] (sq : Squarefree n) (odd : Odd n) :
    DirichletCharacter.IsPrimitive (jacobiCharacter n) := by
  apply primitiveFromWitness
  intro d dv lt
  obtain ⟨q,en⟩ := dv
  have q1 : q≠1 := by intro qE; rw [qE,mul_one] at en; omega
  obtain ⟨p,pr,div⟩ := Nat.exists_prime_and_dvd q1
  obtain ⟨g,e⟩ := div
  let a := d*g
  have E : n=p*a := by rw [en,e]; dsimp only [a]; ring
  have a0 : 0<a := by
    by_contra! non
    exact (NeZero.ne n) (by rw [E,Nat.le_zero.mp non,mul_zero])
  have nd : ¬p∣a := by
    intro h
    obtain ⟨v,e⟩ := h
    have v' : p*p∣n := by rw [E,e,←mul_assoc]; exact dvd_mul_right _ _
    exact (Nat.squarefree_iff_prime_squarefree.mp sq) p pr v'
  have p2 : p≠2 := by
    intro h
    have w : 2∣n := ⟨a,by rwa [h] at E⟩
    have h1 := Nat.odd_iff.mp odd
    omega
  have cop := (pr.coprime_iff_not_dvd).mpr nd
  have dA : d∣a := dvd_mul_right _ _
  clear sq odd lt en e q1
  subst n
  haveI : NeZero (p*a) := ⟨Nat.mul_ne_zero pr.ne_zero a0.ne'⟩
  obtain ⟨u,h,eq⟩ := witnessOddPrime pr p2 a0 cop dA
  refine ⟨u,h,?_⟩
  have e : jacobiCharacter (p*a) u.1= -1 := by
    rw [←ZMod.natCast_zmod_val u.1,atNat,eq,Int.cast_neg,Int.cast_one]
  rw [e]
  norm_num

def evenFour : Character 4 := fromInt χ₄
def evenEight (minus : Bool) : Character 8 := fromInt (if minus then χ₈' else χ₈)

theorem evenFourPrimitive : DirichletCharacter.IsPrimitive evenFour := by
  apply primitiveFromWitness
  intro d dv h
  have div : d∣2 := by interval_cases d <;> norm_num at *
  let u := ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)).unit
  have e : u.1=(3:ZMod 4) := ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)).unit_spec
  have v : u.1.val=3 := by rw [e]; decide
  refine ⟨u,?_,?_⟩
  · rw [v]
    simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' 3 1 d).mpr (by interval_cases d <;> norm_num at *)
  · rw [e]
    change (χ₄ (3:ZMod 4):ℂ)≠1
    have w : χ₄ (3:ZMod 4)= -1 := by decide
    rw [w,Int.cast_neg,Int.cast_one]
    norm_num

theorem evenEightPrimitive (minus : Bool) : DirichletCharacter.IsPrimitive (evenEight minus) := by
  apply primitiveFromWitness
  intro d dv h
  have div : d∣4 := by interval_cases d <;> norm_num at *
  let u := ((ZMod.isUnit_iff_coprime 5 8).mpr (by decide)).unit
  have e : u.1=(5:ZMod 8) := ((ZMod.isUnit_iff_coprime 5 8).mpr (by decide)).unit_spec
  have v : u.1.val=5 := by rw [e]; decide
  refine ⟨u,?_,?_⟩
  · rw [v]
    simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' 5 1 d).mpr (by interval_cases d <;> norm_num at *)
  · rw [e]
    have w : (if minus then χ₈' else χ₈) (5:ZMod 8)= -1 := by
      cases minus <;> decide
    change ((if minus then χ₈' else χ₈) (5:ZMod 8):ℂ)≠1
    rw [w,Int.cast_neg,Int.cast_one]
    norm_num

end EllipticJacobiCharacter

#print axioms EllipticJacobiCharacter.jacobiPrimitive
#print axioms EllipticJacobiCharacter.evenFourPrimitive
#print axioms EllipticJacobiCharacter.evenEightPrimitive
