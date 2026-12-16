module

public import NativeAuxiliaryField
public import NativePhysicalExponents

@[expose] public section

/-! Astra 6.2. One public ledger for the actual retained private rows and
field-indexed auxiliary pivot words. Repeated numerical factors act as
exponents on individual physical atom occurrences. -/
noncomputable section
namespace NativeMixedLedger

open NativeInitializedField NativeRetainedField
open NativePhysicalExponents (fieldPart rationalPart)
open GuardedPublicDependency (unitOrOne unitOrOne_spec)
open PrivateWordProduct (Records)
open FifthSignedSourceWord (RationalKey)
open Finset
open scoped Classical NumberField BigOperators
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

abbrev FieldSlot (k : ℕ) := Option (Fin k)

def slotID {k : ℕ} : FieldSlot k → ℕ
  | none => 0
  | some i => i.val+1

theorem slotID_injective {k : ℕ} : Function.Injective (@slotID k) := by
  intro a b eq
  cases a <;> cases b <;> simp [slotID] at eq ⊢
  exact Fin.ext eq

structure Family (N k : ℕ) where
  level : FieldSlot k → ℕ
  proposal : (j : FieldSlot k) → Proposal N (level j)
  bad : FieldSlot k → ℤ
  probeCount : FieldSlot k → ℕ
  probes : (j : FieldSlot k) → Fin (probeCount j) → SignedCertificates.Probe (proposal j).f

namespace Family
variable {N k : ℕ} (F : Family N k)

abbrev K (j : FieldSlot k) := (F.proposal j).K
abbrev Probe (j : FieldSlot k) := Fin (F.probeCount j)

instance fieldAt (j : FieldSlot k) : Field (F.K j) := inferInstanceAs (Field (F.proposal j).K)
instance numberFieldAt (j : FieldSlot k) : NumberField (F.K j) :=
  inferInstanceAs (NumberField (F.proposal j).K)

def denominator (i : ℕ) : ℕ :=
  if i=0 then (F.proposal none).Q
  else if h : i-1 < k then (F.proposal (some ⟨i-1,h⟩)).Q else 1

theorem denominator_slot (j : FieldSlot k) : F.denominator (slotID j) = (F.proposal j).Q := by
  cases j with
  | none => simp [denominator, slotID]
  | some f =>
    simp [denominator, slotID, f.isLt]

def keyResidue : RationalKey → ZMod N
  | .sign => -1
  | .prime p => p
  | .denominator i => F.denominator i

def keyValue [NeZero N] (b : RationalKey) := unitOrOne (F.keyResidue b)

theorem sign_value [NeZero N] : (F.keyValue .sign : ZMod N) = -1 :=
  unitOrOne_spec isUnit_one.neg

theorem denominator_value [NeZero N] (j : FieldSlot k) (hq : IsUnit ((F.proposal j).Q : ZMod N)) :
    (F.keyValue (.denominator (slotID j)) : ZMod N) = (F.proposal j).Q := by
  change (unitOrOne (F.denominator (slotID j) : ZMod N) : ZMod N) = (F.proposal j).Q
  rw [F.denominator_slot]
  exact unitOrOne_spec hq

theorem prime_value [NeZero N] (p : ℕ) (pp : p.Prime) (rough : ¬p∣N) :
    (F.keyValue (.prime p) : ZMod N) = p :=
  unitOrOne_spec ((ZMod.isUnit_iff_coprime _ _).mpr (pp.coprime_iff_not_dvd.mpr rough))

end Family

structure Archive (raw k : ℕ) where
  privateRows : NativePhysicalPrepared.Returned raw
  pivotRows : List ((ℕ×ℕ) × (Fin k × MainInternalRequestLoop.Word))

namespace Archive
variable {N raw k : ℕ} (A : Archive raw k)

abbrev Row := Fin A.privateRows.length ⊕ Fin A.pivotRows.length

def origin : A.Row → FieldSlot k
  | .inl _ => none
  | .inr r => some (A.pivotRows.get r).2.1

def record : A.Row → Records
  | .inl r => (A.privateRows.get r).2
  | .inr r => [((A.pivotRows.get r).1, (A.pivotRows.get r).2.2)]

def fieldRecord (j : FieldSlot k) (r : A.Row) : Records :=
  if A.origin r = j then A.record r else []

abbrev Atom (j : FieldSlot k) := Σ r : A.Row, RecordIndex (A.fieldRecord j r)

def atomAt (j : FieldSlot k) (i : A.Atom j) := recordAtom (A.fieldRecord j i.1) i.2

def exponent (r : A.Row) (j : FieldSlot k) (i : A.Atom j) : ℤ :=
  if i.1 = r then recordMultiplicity (A.fieldRecord j i.1) i.2 else 0

def sparse (r : A.Row) := NativePhysicalExponents.sparse (slotID (A.origin r)) (A.record r)

def rationalBase : Finset RationalKey := (univ : Finset A.Row).biUnion (fun r => (A.sparse r).support)

theorem rational_covers (r : A.Row) : (A.sparse r).support ⊆ A.rationalBase :=
  fun _ hb => mem_biUnion.mpr ⟨r, mem_univ _, hb⟩

def target (privateValue : Fin raw → ZMod N) : A.Row → ZMod N
  | .inl r => privateValue (A.privateRows.get r).1
  | .inr _ => 1

def fieldProblem [NeZero N] (F : Family N k) (j : FieldSlot k) :=
  problem (F.proposal j) (univ : Finset (A.Atom j)) (A.atomAt j)
    (NativePhysicalPrepared.keep (F.bad j)) (F.probes j)

def ledger [NeZero N] (F : Family N k) (privateValue : Fin raw → ZMod N) :
    PublicDependencyLedger.Ledger N (FieldSlot k) A.Row RationalKey F.K A.Atom F.Probe where
  fields := univ
  base := A.rationalBase
  offered := univ
  field := A.fieldProblem F
  value := fun r => unitOrOne (A.target privateValue r)
  rat := F.keyValue
  er := fun r => A.sparse r
  ea := A.exponent

theorem column_field [NeZero N] (F : Family N k) (r : A.Row) (j : FieldSlot k)
    (units : PrivateWordProduct.units N (F.proposal j).Q (F.proposal j).r (A.fieldRecord j r)) :
    ((∏ i : A.Atom j, (A.fieldProblem F j).x i ^ A.exponent r j i : (ZMod N)ˣ) : ZMod N) =
      fieldPart (F.proposal j) (A.fieldRecord j r) := by
  rw [← univ_sigma_univ, Finset.prod_sigma]
  rw [Finset.prod_eq_single r]
  · simp only [exponent, if_pos rfl]
    exact NativePhysicalExponents.field_ledger (F.proposal j) (A.fieldRecord j r)
      (NativePhysicalPrepared.keep (F.bad j)) (F.probes j) units
  · intro s _ diff
    simp only [exponent, if_neg diff, zpow_zero, prod_const_one]
  · simp

theorem row_certificate [NeZero N] (F : Family N k) (privateValue : Fin raw → ZMod N) (r : A.Row)
    (hq : IsUnit ((F.proposal (A.origin r)).Q : ZMod N))
    (units : PrivateWordProduct.units N (F.proposal (A.origin r)).Q (F.proposal (A.origin r)).r (A.record r))
    (covered : ∀ w ∈ A.record r, ∀ a ∈ w.2, ∀ pe ∈ a.rational, pe.1.Prime ∧ ¬pe.1∣N)
    (targeted : PrivateWordProduct.value N (F.proposal (A.origin r)).Q (F.proposal (A.origin r)).r
      (A.record r) = A.target privateValue r) :
    (A.ledger F privateValue).identity r ∧
      ((A.ledger F privateValue).value r : ZMod N) = A.target privateValue r := by
  let j := A.origin r
  let P := F.proposal j
  have rational :=
    NativePhysicalExponents.rational_ledger P (slotID j) F.keyValue F.sign_value (F.denominator_value j hq)
      (A.record r) (fun w hw a ha pe hpe =>
        let cert := covered w hw a ha pe hpe
        F.prime_value pe.1 cert.1 cert.2) A.rationalBase (A.rational_covers r)
  have rational' : ((∏ b ∈ A.rationalBase, F.keyValue b ^ A.sparse r b : (ZMod N)ˣ) : ZMod N) =
      rationalPart P (A.record r) := rational
  let fieldTerm := fun s : FieldSlot k =>
    ∏ i : A.Atom s, (A.fieldProblem F s).x i ^ A.exponent r s i
  have fieldRhs : ((∏ s : FieldSlot k, fieldTerm s : (ZMod N)ˣ) : ZMod N) = fieldPart P (A.record r) := by
    rw [Units.coe_prod, Finset.prod_eq_single j]
    · have same : A.fieldRecord j r = A.record r := by simp [fieldRecord, j]
      rw [A.column_field F r j (same.symm ▸ units), same]
    · intro s _ diff
      have empty : A.fieldRecord s r = [] := if_neg (Ne.symm diff)
      have no : PrivateWordProduct.units N (F.proposal s).Q (F.proposal s).r (A.fieldRecord s r) := by
        simp [empty, PrivateWordProduct.units]
      rw [A.column_field F r s no, empty]
      rfl
    · simp
  let D := A.ledger F privateValue
  let rhs := (∏ v ∈ D.base,D.rat v^D.er r v)*∏s∈D.fields, ∏i∈(D.field s).I,(D.field s).x i^D.ea r s i
  have rhsValue : (rhs : ZMod N) = A.target privateValue r := by
    change ((∏ b ∈ A.rationalBase, F.keyValue b ^ A.sparse r b : (ZMod N)ˣ) : ZMod N) *
      ((∏ s : FieldSlot k, fieldTerm s : (ZMod N)ˣ) : ZMod N) = _
    rw [rational',fieldRhs]
    exact (NativePhysicalExponents.split P _).symm.trans targeted
  have val : (D.value r : ZMod N) = A.target privateValue r :=
    unitOrOne_spec (rhsValue ▸ rhs.isUnit)
  refine ⟨?_,val⟩
  show D.value r = rhs
  exact Units.ext (val.trans rhsValue.symm)

end Archive
end NativeMixedLedger
