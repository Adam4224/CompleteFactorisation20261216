module

public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Astra 6.2. Exact rank-two primary torsion counts give surjective
adjacent multiplication maps and compatible lifts of a basis at the
first level. -/
noncomputable section
namespace BitPrimaryTorsionTower

variable (G : Type*) [AddCommGroup G]

def torsion (n : ℕ) : AddSubgroup G := (n • AddMonoidHom.id G).ker

theorem mem_torsion {n : ℕ} {x : G} : x∈torsion G n ↔ n • x=0 := Iff.rfl

variable {G} {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Level (G : Type*) [AddCommGroup G] (ℓ k : ℕ) :=
  torsion G (ℓ^k)

def step (k : ℕ) : Level G ℓ (k+1)→+Level G ℓ k where
  toFun P := ⟨ℓ • P.val,by
    have h : (ℓ^(k+1)) • P.val=0 := P.property
    change ℓ^k • ℓ • P.val=0
    rw [←mul_nsmul',←pow_succ,h]⟩
  map_zero' := Subtype.ext (nsmul_zero _)
  map_add' P Q := Subtype.ext (nsmul_add _ _ _)

private def kerStep (k : ℕ) : (step (G:=G) (ℓ:=ℓ) k).ker ≃ torsion G ℓ where
  toFun P := ⟨P.val.val,congrArg Subtype.val P.property⟩
  invFun Q := ⟨⟨Q.val,by
    change ℓ^(k+1) • Q.val=0
    rw [pow_succ,mul_nsmul',show ℓ • Q.val=0 from Q.property,nsmul_zero]⟩,
    Subtype.ext Q.property⟩
  left_inv P := Subtype.ext (Subtype.ext rfl)
  right_inv Q := Subtype.ext rfl

variable (count : ∀ k : ℕ,Nat.card (Level G ℓ k)=ℓ^(2*k))

include count in
theorem finiteLevel (k : ℕ) : Finite (Level G ℓ k) :=
  Nat.finite_of_card_ne_zero (by rw [count]; exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)

include count in
theorem step_surjective (k : ℕ) : Function.Surjective (step (G:=G) (ℓ:=ℓ) k) := by
  let f := step (G:=G) (ℓ:=ℓ) k
  letI : Finite (Level G ℓ k) := finiteLevel count k
  letI : Finite (Level G ℓ (k+1)) := finiteLevel count (k+1)
  have ker : Nat.card f.ker=ℓ^2 := by
    have e := Nat.card_congr (kerStep (G:=G) (ℓ:=ℓ) k)
    have c := count 1
    simp only [Level,pow_one,mul_one] at c
    exact e.trans c
  have range : Nat.card (Level G ℓ (k+1))=Nat.card f.ker*Nat.card f.range := by
    have e := f.ker.card_mul_index
    have q := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
    rw [AddSubgroup.index,q] at e
    exact e.symm
  rw [count,ker,show 2*(k+1)=2+2*k by omega,pow_add] at range
  have cardRange : Nat.card f.range=Nat.card (Level G ℓ k) := by
    rw [count]
    have e : 0<ℓ^2 := pow_pos (Fact.out : ℓ.Prime).pos _
    exact (Nat.eq_of_mul_eq_mul_left e range).symm
  have subtypeOnto : Function.Surjective (Subtype.val : f.range→Level G ℓ k) := by
    letI : Fintype (Level G ℓ k) := Fintype.ofFinite _
    letI : Fintype f.range := Fintype.ofFinite _
    apply (Fintype.bijective_iff_injective_and_card _).2
      ⟨Subtype.val_injective,by simpa only [Nat.card_eq_fintype_card] using cardRange⟩ |>.2
  intro P
  obtain ⟨Q,e⟩ := subtypeOnto P
  obtain ⟨R,hR⟩ := Q.property
  exact ⟨R,hR.trans e⟩

def linearFirst : Module (ZMod ℓ) (torsion G ℓ) :=
  AddCommGroup.zmodModule (fun x=>Subtype.ext x.property)

def firstBasis : (Fin 2→ZMod ℓ) ≃+ torsion G ℓ := by
  letI : Module (ZMod ℓ) (torsion G ℓ) := linearFirst
  letI : Finite (torsion G ℓ) := by simpa only [Level,pow_one] using finiteLevel count 1
  letI : Fintype (torsion G ℓ) := Fintype.ofFinite _
  letI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have h : Fintype.card (torsion G ℓ)=ℓ^2 := by
    simpa only [Level,pow_one,mul_one,Nat.card_eq_fintype_card] using count 1
  have e := Module.card_eq_pow_finrank (K:=ZMod ℓ) (V:=torsion G ℓ)
  rw [ZMod.card] at e
  have d : Module.finrank (ZMod ℓ) (torsion G ℓ)=2 :=
    Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le (e.symm.trans h)
  exact (Module.finBasisOfFinrankEq (ZMod ℓ) (torsion G ℓ) d).equivFun.symm.toAddEquiv

/-- A first-level point admits a coherent tower at all higher
prime-power torsion levels. -/
def lift (P : Level G ℓ 1) : ∀ k : ℕ,Level G ℓ (k+1)
  | 0 => P
  | k+1 => (step_surjective count (k+1) (lift P k)).choose

theorem lift_step (P : Level G ℓ 1) (k : ℕ) :
    (ℓ:ℕ) • (lift count P (k+1)).val=(lift count P k).val :=
  congrArg Subtype.val ((step_surjective count (k+1) (lift count P k)).choose_spec)

end BitPrimaryTorsionTower

set_option linter.hashCommand false in
#print axioms BitPrimaryTorsionTower.lift_step
set_option linter.hashCommand false in
#print axioms BitPrimaryTorsionTower.firstBasis
