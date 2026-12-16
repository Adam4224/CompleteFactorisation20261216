module

public import NativeEulerJacobi
public import NativeSmallUnitPrime
public import NativeUnitSeparator

@[expose] public section

/-! Astra 6.2. The Euler--Jacobi liars form a genuine subgroup of
the residue units. The small-prime character theorem detects every
proper such subgroup using exactly the native scan bound. -/
noncomputable section
namespace NativeEulerLiar
open NativeEulerJacobi CharacterPhases

theorem jacobi_congr {m : ℕ} {a b : ℤ} (same : (a : ZMod m)=(b : ZMod m)) :
    jacobiSym a m=jacobiSym b m :=
  jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ _).mp same)

def jacobiMap (m : ℕ) [NeZero m] : ZMod m→*ZMod m where
  toFun r := (jacobiSym (r.val : ℤ) m : ZMod m)
  map_one' := by
    change (jacobiSym (((1:ZMod m).val:ℕ):ℤ) m : ZMod m)=1
    rw [jacobi_congr (b:=1) (by simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_one]),
      jacobiSym.one_left,Int.cast_one]
  map_mul' a b := by
    change (jacobiSym (((a*b).val:ℕ):ℤ) m : ZMod m)=
      (jacobiSym (a.val:ℤ) m : ZMod m)*(jacobiSym (b.val:ℤ) m : ZMod m)
    rw [jacobi_congr (b:=(a.val:ℤ)*(b.val:ℤ)) (by simp only [Int.cast_natCast,Int.cast_mul,ZMod.natCast_zmod_val]),
      jacobiSym.mul_left,Int.cast_mul]

theorem jacobiMap_int (m : ℕ) [NeZero m] (a : ℤ) :
    jacobiMap m (a : ZMod m)=(jacobiSym a m : ZMod m) := by
  change (jacobiSym (((a:ZMod m).val:ℕ):ℤ) m : ZMod m)=_
  rw [jacobi_congr (b:=a) (by simp only [Int.cast_natCast,ZMod.natCast_zmod_val])]

def liars (m : ℕ) [NeZero m] : Subgroup (ZMod m)ˣ :=
  ((powMonoidHom (m/2)).comp (Units.coeHom (ZMod m))).eqLocus
    ((jacobiMap m).comp (Units.coeHom (ZMod m)))

theorem mem_liars (m : ℕ) [NeZero m] (u : (ZMod m)ˣ) :
    u∈liars m ↔ (u:ZMod m)^(m/2)=jacobiMap m u := Iff.rfl

theorem residue_pass (m a : ℕ) [NeZero m] (u : (ZMod m)ˣ) (ua : (u:ZMod m)=(a:ZMod m))
    (ok : atBase m a=true) : u∈liars m := by
  rw [mem_liars,ua,←Int.cast_natCast]
  rw [jacobiMap_int,Int.cast_natCast]
  exact ((atBase_iff m a).mp ok).2

theorem bound_at (C : ℕ) (hC : NativeSmallUnitPrime.SeparatingPrime C) :
    ∀ m,0<m → ∀ [NeZero m], 1<m → liars m≠⊤ →
      ∃ a,0<a ∧ a≤bound C m ∧ atBase m a=false := by
  intro m mp inst m1 proper
  obtain ⟨χ,non,hχ⟩ := NativeUnitSeparator.character mp (liars m) proper
  obtain ⟨p,prime,ps,pm,pχ⟩ := hC m mp χ non
  let a := p % m
  have ap : 0<a := by
    apply Nat.pos_of_ne_zero
    intro e
    have mpd : m∣p := Nat.dvd_of_mod_eq_zero e
    have eq := (Nat.dvd_prime_two_le prime m1).mp mpd
    exact pm (eq.symm ▸ dvd_refl p)
  have am : a<m := Nat.mod_lt p mp
  have ak : a≤bound C m := le_min (by omega) ((Nat.mod_le p m).trans ps)
  have unit := (ZMod.isUnit_iff_coprime p m).mpr ((prime.coprime_iff_not_dvd).mpr pm)
  let u := unit.unit
  have up : (u:ZMod m)=(p:ZMod m) := unit.unit_spec
  have ua : (u:ZMod m)=(a:ZMod m) := up.trans (ZMod.natCast_mod p m).symm
  refine ⟨a,ap,ak,?_⟩
  cases h : atBase m a with
  | false => rfl
  | true =>
    exact (pχ (by rw [←up]; exact hχ u (residue_pass m a u ua h))).elim

theorem bound_of_proper (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ C : ℕ,0<C ∧ ∀ m,0<m → ∀ [NeZero m], 1<m → liars m≠⊤ →
      ∃ a,0<a ∧ a≤bound C m ∧ atBase m a=false := by
  obtain ⟨C,Cp,hC⟩ := NativeSmallUnitPrime.next_unit rh grh
  exact ⟨C,Cp,bound_at C hC⟩

end NativeEulerLiar
