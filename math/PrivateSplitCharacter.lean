module

public import CharacterPhases
public import ImprimitiveEuler
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

/-! Astra 6.2. The actual odd Dirichlet character for roots of
r² = -M. Its conductor can vary with the factoring input. -/
noncomputable section
namespace PrivateSplitCharacter
open DirichletCharacter CharacterPhases
open scoped Classical

def symbol (M : ℕ) (x : ZMod M) : ℤ := jacobiSym x.valMinAbs M

theorem symbolInt (M : ℕ) (a : ℤ) : symbol M a=jacobiSym a M := by
  apply jacobiSym.mod_left'
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).mp (ZMod.coe_valMinAbs (a : ZMod M))

def jacobi (M : ℕ) [NeZero M] : DirichletCharacter ℤ M where
  toFun := symbol M
  map_one' := by simpa only [Int.cast_one,jacobiSym.one_left] using symbolInt M 1
  map_mul' := by
    intro a b
    let A := a.valMinAbs
    let B := b.valMinAbs
    have eq : ((A*B:ℤ):ZMod M)=a*b := by simp [A,B,ZMod.coe_valMinAbs]
    change symbol M (a*b)=symbol M a*symbol M b
    rw [←eq,symbolInt,jacobiSym.mul_left];rfl
  map_nonunit' := by
    intro a na
    have cop : ¬a.val.Coprime M := fun h => na ((ZMod.natCast_zmod_val a) ▸ (ZMod.isUnit_iff_coprime _ _).mpr h)
    have eq : ((a.val:ℤ):ZMod M)=a := by simp [ZMod.natCast_zmod_val]
    change symbol M a=0
    calc
      symbol M a = jacobiSym (a.val:ℤ) M := by rw [←symbolInt];exact congrArg (symbol M) eq.symm
      _ = 0 := by
        apply jacobiSym.eq_zero_iff_not_coprime.mpr
        simpa only [Int.gcd_eq_natAbs,Int.natAbs_natCast] using cop

def four (M : ℕ) : DirichletCharacter ℤ 4 := if M%4=1 then ZMod.χ₄ else 1

def whole (M : ℕ) [NeZero M] : DirichletCharacter ℤ (4*M) :=
  changeLevel (dvd_mul_right 4 M) (four M) * changeLevel (dvd_mul_left M 4) (jacobi M)

theorem liftInt {m n : ℕ} (χ : DirichletCharacter ℤ m) (dv : m∣n) (a : ℤ) (un : IsUnit (a:ZMod n)) :
    changeLevel dv χ (a:ZMod n)=χ (a:ZMod m) := by
  have h := changeLevel_eq_cast_of_dvd χ dv un.unit
  rwa [un.unit_spec,ZMod.cast_intCast dv] at h

theorem wholeInt (M : ℕ) [NeZero M] (a : ℤ) (un : IsUnit (a:ZMod (4*M))) :
    whole M (a:ZMod (4*M))=four M (a:ZMod 4)*jacobiSym a M := by
  rw [whole,MulChar.mul_apply,liftInt _ _ a un,liftInt _ _ a un]
  rw [show jacobi M (a:ZMod M)=symbol M a from rfl,symbolInt]

theorem minus (M : ℕ) [NeZero M] (odd : Odd M) : whole M (-1) = -1 := by
  have un : IsUnit ((-1:ℤ):ZMod (4*M)) := by simp
  have h := wholeInt M (-1) un
  rw [Int.cast_neg,Int.cast_one,jacobiSym.at_neg_one odd] at h
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp odd) with m|m
  · rw [four,if_pos m,ZMod.χ₄_nat_one_mod_four m,mul_one] at h
    exact h.trans (by decide)
  · rw [four,if_neg (by omega),ZMod.χ₄_nat_three_mod_four m,
        MulChar.one_apply (by simp),one_mul] at h
    exact h

def character (M : ℕ) [NeZero M] : Character (4*M) := (whole M).ringHomComp (Int.castRingHom ℂ)

theorem nonprincipal (M : ℕ) [NeZero M] (odd : Odd M) : character M≠1 := by
  intro h
  have eq := congrArg (fun χ : Character (4*M) => χ (-1)) h
  change ((whole M (-1):ℤ):ℂ)=(1:Character (4*M)) (-1) at eq
  rw [minus M odd,MulChar.one_apply (by simp)] at eq
  norm_num at eq

theorem primeValue (M : ℕ) [NeZero M] (odd : Odd M) {p : ℕ} (pr : p.Prime) (cop : p.Coprime (4*M)) :
    character M p=(jacobiSym (-(M:ℤ)) p:ℂ) := by
  have pn : p≠2 := fun eq => (pr.coprime_iff_not_dvd.mp cop) (eq ▸ dvd_mul_of_dvd_left (by decide : 2∣4) M)
  have po := pr.eq_two_or_odd'.resolve_left pn
  have un := (ZMod.isUnit_iff_coprime p (4*M)).mpr cop
  have h := wholeInt M (p:ℤ) (by simpa using un)
  simp only [Int.cast_natCast] at h
  change ((whole M (p:ZMod (4*M)):ℤ):ℂ)=_
  apply congrArg (fun j : ℤ => (j:ℂ))
  rw [h,jacobiSym.neg _ po]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp odd) with m|m
  · simp only [four,m,if_true]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four m po]
  · have n : M%4≠1 := by omega
    simp only [four,if_neg n,MulChar.one_apply (show IsUnit (p:ZMod 4) from
      (ZMod.isUnit_iff_coprime _ _).mpr (cop.coprime_dvd_right (dvd_mul_right 4 M))),one_mul]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp po) with p1|p3
    · rw [ZMod.χ₄_nat_one_mod_four p1,one_mul,jacobiSym.quadratic_reciprocity_one_mod_four' odd p1]
    · rw [ZMod.χ₄_nat_three_mod_four p3,jacobiSym.quadratic_reciprocity_three_mod_four m p3];ring

end PrivateSplitCharacter
#print axioms PrivateSplitCharacter.nonprincipal
#print axioms PrivateSplitCharacter.primeValue
