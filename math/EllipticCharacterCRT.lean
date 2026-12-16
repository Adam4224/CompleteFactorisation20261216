module

public import EllipticKroneckerEulerLaws
public import Mathlib.Data.ZMod.Units

@[expose] public section

/-! Astra 6.2. CRT products of the actual Dirichlet characters preserve
their primitive conductors on disjoint moduli. -/

noncomputable section
namespace EllipticCharacterCRT
open CharacterPhases
open scoped Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 9500

def crtUnit {m n : ℕ} (cop : m.Coprime n)
    (a : (ZMod m)ˣ) (b : (ZMod n)ˣ) : (ZMod (m*n))ˣ := by
  let e := ZMod.chineseRemainder cop
  let u : (ZMod m × ZMod n)ˣ :=
    ⟨(a,b),(↑a⁻¹,↑b⁻¹),by apply Prod.ext <;> simp,by apply Prod.ext <;> simp⟩
  exact Units.map e.symm.toMonoidHom u

theorem crtValues {m n : ℕ} [NeZero m] [NeZero n] (cop : m.Coprime n)
    (a : (ZMod m)ˣ) (b : (ZMod n)ˣ) :
    let u := crtUnit cop a b
    (((u.val.val:ℕ):ZMod m)=(a:ZMod m)) ∧ (((u.val.val:ℕ):ZMod n)=(b:ZMod n)) := by
  letI : NeZero (m*n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let e := ZMod.chineseRemainder cop
  let u := crtUnit cop a b
  have eq : e u.1=((a:ZMod m),(b:ZMod n)) := e.apply_symm_apply _
  have h := map_natCast e u.1.val
  change e ((u.1.val:ℕ):ZMod (m*n))=((u.1.val:ZMod m),(u.1.val:ZMod n)) at h
  rw [ZMod.natCast_zmod_val,eq] at h
  exact ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩

theorem valLevel {m n : ℕ} [NeZero n] (div : m∣n) (u : (ZMod n)ˣ) :
    ((ZMod.unitsMap div u).1:ZMod m)=(u.1.val:ZMod m) := by
  change ZMod.castHom div (ZMod m) u.1=_
  have e := map_natCast (ZMod.castHom div (ZMod m)) u.1.val
  rwa [ZMod.natCast_zmod_val] at e

theorem valueLevel {m n : ℕ} [NeZero n] (div : m∣n) (χ : Character m) (u : (ZMod n)ˣ) :
    DirichletCharacter.changeLevel div χ u.1=χ (u.1.val:ZMod m) := by
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
  change χ (ZMod.castHom div (ZMod m) u.1)=_
  exact congrArg χ (valLevel div u)

theorem factorValue {m n : ℕ} [NeZero n] {χ : Character n}
    (through : χ.FactorsThrough m) (u : (ZMod n)ˣ) (triv : (u.1.val:ZMod m)=1) :
    χ u.1=1 := by
  obtain ⟨div,ψ,h⟩ := through
  rw [h,valueLevel div ψ u,triv,map_one]

theorem natCastDown {n m : ℕ} (div : m∣n) (v : ℕ)
    (one : (v:ZMod n)=1) : (v:ZMod m)=1 := by
  have e := congrArg (ZMod.castHom div (ZMod m)) one
  rw [map_natCast,map_one] at e
  exact e

private theorem valOneDiv (n v : ℕ) (one : (v:ZMod n)=1) : (n:ℤ)∣(v:ℤ)-1 := by
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub (v:ℤ) 1 n).mp
      (by simpa only [Int.cast_natCast,Int.cast_one] using one) with ⟨r,h⟩
  exact ⟨-r,by linear_combination -h⟩

private theorem valOneOfDiv (n v : ℕ) (div : (n:ℤ)∣(v:ℤ)-1) : (v:ZMod n)=1 := by
  have d : (n:ℤ)∣1-(v:ℤ) := by
    obtain ⟨r,h⟩ := div
    exact ⟨-r,by linear_combination -h⟩
  simpa only [Int.cast_natCast,Int.cast_one] using (ZMod.intCast_eq_intCast_iff_dvd_sub (v:ℤ) 1 n).mpr d

theorem productCRTValue {m n : ℕ} [NeZero m] [NeZero n] (cop : m.Coprime n)
    (χ : Character m) (ψ : Character n) (a : (ZMod m)ˣ) (b : (ZMod n)ˣ) :
    (DirichletCharacter.changeLevel (dvd_mul_right m n) χ *
      DirichletCharacter.changeLevel (dvd_mul_left n m) ψ) (crtUnit cop a b).1=χ a.1*ψ b.1 := by
  letI : NeZero (m*n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [MulChar.mul_apply,valueLevel,valueLevel,(crtValues cop a b).1,(crtValues cop a b).2]

private theorem combineDiv {m n d : ℕ} (cop : m.Coprime n) (div : d∣m*n) {z : ℤ}
    (a : ((d.gcd m:ℕ):ℤ)∣z) (b : ((d.gcd n:ℕ):ℤ)∣z) : (d:ℤ)∣z := by
  have eq : d.gcd m*d.gcd n=d := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime cop).mpr div
  have A : d.gcd m∣z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr a
  have B : d.gcd n∣z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr b
  have both := (cop.gcd_both d d).mul_dvd_of_dvd_of_dvd A B
  rw [eq] at both
  exact Int.natAbs_dvd_natAbs.mp (by simpa using both)

private theorem leftFactors {m n d : ℕ} [NeZero m] [NeZero n] (cop : m.Coprime n)
    (χ : Character m) (ψ : Character n)
    (F : (DirichletCharacter.changeLevel (dvd_mul_right m n) χ *
      DirichletCharacter.changeLevel (dvd_mul_left n m) ψ).FactorsThrough d) :
    χ.FactorsThrough (d.gcd m) := by
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (Nat.gcd_dvd_right d m)]
  intro a ah
  let u := crtUnit cop a 1
  have ca := (crtValues cop a 1).1
  have cb := (crtValues cop a 1).2
  change (u.1.val:ZMod m)=a.1 at ca
  change (u.1.val:ZMod n)=1 at cb
  have reduced : (u.1.val:ZMod (d.gcd m))=1 := by
    let hom := ZMod.castHom (Nat.gcd_dvd_right d m) (ZMod (d.gcd m))
    have e := congrArg hom ca
    rw [map_natCast] at e
    have ah' := congrArg Units.val (show ZMod.unitsMap (Nat.gcd_dvd_right d m) a=1 from ah)
    change hom a.1=1 at ah'
    exact e.trans ah'
  have A := valOneDiv (d.gcd m) u.1.val reduced
  have B := valOneDiv (d.gcd n) u.1.val (natCastDown (Nat.gcd_dvd_right d n) _ cb)
  have c : (u.1.val:ZMod d)=1 := valOneOfDiv _ _ (combineDiv cop F.dvd A B)
  haveI : NeZero (m*n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have e := factorValue F u c
  rw [productCRTValue cop χ ψ a 1,Units.val_one,map_one,mul_one] at e
  exact Units.ext e

private theorem rightFactors {m n d : ℕ} [NeZero m] [NeZero n] (cop : m.Coprime n)
    (χ : Character m) (ψ : Character n)
    (F : (DirichletCharacter.changeLevel (dvd_mul_right m n) χ *
      DirichletCharacter.changeLevel (dvd_mul_left n m) ψ).FactorsThrough d) :
    ψ.FactorsThrough (d.gcd n) := by
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (Nat.gcd_dvd_right d n)]
  intro b bh
  let u := crtUnit cop 1 b
  have ca := (crtValues cop 1 b).1
  have cb := (crtValues cop 1 b).2
  change (u.1.val:ZMod m)=1 at ca
  change (u.1.val:ZMod n)=b.1 at cb
  have reduced : (u.1.val:ZMod (d.gcd n))=1 := by
    let hom := ZMod.castHom (Nat.gcd_dvd_right d n) (ZMod (d.gcd n))
    have e := congrArg hom cb
    rw [map_natCast] at e
    have bh' := congrArg Units.val (show ZMod.unitsMap (Nat.gcd_dvd_right d n) b=1 from bh)
    change hom b.1=1 at bh'
    exact e.trans bh'
  have A := valOneDiv (d.gcd m) u.1.val (natCastDown (Nat.gcd_dvd_right d m) _ ca)
  have B := valOneDiv (d.gcd n) u.1.val reduced
  have c : (u.1.val:ZMod d)=1 := valOneOfDiv _ _ (combineDiv cop F.dvd A B)
  haveI : NeZero (m*n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have e := factorValue F u c
  rw [productCRTValue cop χ ψ 1 b,Units.val_one,map_one,one_mul] at e
  exact Units.ext e

theorem productPrimitive {m n : ℕ} [NeZero m] [NeZero n] (cop : m.Coprime n)
    {χ : Character m} {ψ : Character n} (c : DirichletCharacter.IsPrimitive χ) (p : DirichletCharacter.IsPrimitive ψ) :
    DirichletCharacter.IsPrimitive (DirichletCharacter.changeLevel (dvd_mul_right m n) χ *
      DirichletCharacter.changeLevel (dvd_mul_left n m) ψ) := by
  let K := DirichletCharacter.changeLevel (dvd_mul_right m n) χ *
    DirichletCharacter.changeLevel (dvd_mul_left n m) ψ
  let d := K.conductor
  have J := K.factorsThrough_conductor
  have H1 := leftFactors cop χ ψ J
  have H2 := rightFactors cop χ ψ J
  have N1 : m≤d.gcd m := by
    have k := Nat.sInf_le (show d.gcd m∈χ.conductorSet from H1)
    calc
      m = χ.conductor := c.symm
      _ ≤ d.gcd m := k
  have N2 : n≤d.gcd n := by
    have k := Nat.sInf_le (show d.gcd n∈ψ.conductorSet from H2)
    calc
      n = ψ.conductor := p.symm
      _ ≤ d.gcd n := k
  have mD : m∣d := by
    have gg : d.gcd m=m := le_antisymm (Nat.gcd_le_right _ (Nat.pos_of_ne_zero (NeZero.ne m))) N1
    exact gg ▸ Nat.gcd_dvd_left d m
  have nD : n∣d := by
    have gg : d.gcd n=n := le_antisymm (Nat.gcd_le_right _ (Nat.pos_of_ne_zero (NeZero.ne n))) N2
    exact gg ▸ Nat.gcd_dvd_left d n
  exact Nat.dvd_antisymm J.dvd (cop.mul_dvd_of_dvd_of_dvd mD nD)

end EllipticCharacterCRT

#print axioms EllipticCharacterCRT.productPrimitive
