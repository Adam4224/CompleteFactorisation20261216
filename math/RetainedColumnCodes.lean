module

public import RetainedSparseAssembly
public import NativeFixedLedger
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-! Astra 6.2. Numeric keys for sorting the physical sparse columns.
Tags distinguish every variant, and paired data retain the field and
the full prime/slope or probe address. -/
namespace RetainedColumnCodes
open NativeMixedLedger FifthSignedSourceWord
open scoped Classical

def residue : (p : ℕ) → ZMod p → ℕ
  | 0,x => Encodable.encode (show ℤ from x)
  | _+1,x => x.val

theorem residue_injective (p : ℕ) : Function.Injective (residue p) := by
  cases p with
  | zero => exact Encodable.encode_injective (α:=ℤ)
  | succ p => exact ZMod.val_injective (p+1)

def label (l : SelectedFieldColumns.Label) : ℕ := Nat.pair l.1 (residue l.1 l.2)

theorem label_injective : Function.Injective label := by
  rintro ⟨p,r⟩ ⟨q,s⟩ e
  have h := Nat.pair_eq_pair.mp e
  have pq : p=q := h.1
  subst q
  exact congrArg (fun x : ZMod p => (⟨p,x⟩ : SelectedFieldColumns.Label)) (residue_injective p h.2)

def rational : RationalKey→ℕ
  | .sign => Nat.pair 0 0
  | .prime p => Nat.pair 1 p
  | .denominator j => Nat.pair 2 j

theorem rational_injective : Function.Injective rational := by
  intro a b h
  cases a <;> cases b <;> simp_all [rational, Nat.pair_eq_pair]

variable {k : ℕ} (count : FieldSlot k→ℕ)
local notation "P" => (fun f : FieldSlot k=>Fin (count f))
local notation "Inner" => PublicDependencyLedger.Key (FieldSlot k) RationalKey P
local notation "Outer" => PrintedPublicMatrixLayout.Key (FieldSlot k) RationalKey P

def inner : Inner→ℕ
  | .rational b => Nat.pair 0 (rational b)
  | .ideal f z => Nat.pair 1 (Nat.pair (slotID f) (label z))
  | .probe f j => Nat.pair 2 (Nat.pair (slotID f) j.val)

theorem inner_injective : Function.Injective (inner count) := by
  intro a b eq
  cases a <;> cases b <;> simp only [inner, Nat.pair_eq_pair] at eq
  all_goals try (exact False.elim eq.1)
  all_goals try (exfalso; have _tag := eq.1; omega)
  case rational.rational x y =>
    exact congrArg PublicDependencyLedger.Key.rational (rational_injective eq.2)
  case ideal.ideal f z g w =>
    have e : f=g := slotID_injective eq.2.1
    have s : z=w := label_injective eq.2.2
    rw [e,s]
  case probe.probe f i g j =>
    have e : f=g := slotID_injective eq.2.1
    subst g
    exact congrArg (PublicDependencyLedger.Key.probe f) (Fin.ext eq.2.2)

def code : Outer→ℕ
  | .certificate c => Nat.pair 0 (inner count c)
  | .occurrence f => Nat.pair 1 (slotID f)
  | .normPrime p => Nat.pair 2 p
  | .normSign => Nat.pair 3 0
  | .privateParity => Nat.pair 4 0

theorem injective : Function.Injective (code count) := by
  intro a b eq
  cases a <;> cases b <;> simp only [code, Nat.pair_eq_pair] at eq
  all_goals try (exact False.elim eq.1)
  all_goals try (exfalso; have _tag := eq.1; omega)
  case certificate.certificate x y =>
    exact congrArg PrintedPublicMatrixLayout.Key.certificate (inner_injective count eq.2)
  case occurrence.occurrence f g =>
    exact congrArg PrintedPublicMatrixLayout.Key.occurrence (slotID_injective eq.2)
  case normPrime.normPrime p q =>
    exact congrArg PrintedPublicMatrixLayout.Key.normPrime eq.2
  case normSign.normSign => rfl
  case privateParity.privateParity => rfl

end RetainedColumnCodes
#print axioms RetainedColumnCodes.injective
