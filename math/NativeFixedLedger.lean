module

public import NativeFixedProblem

@[expose] public section

/-! Astra 6.2. Preserve the actual raw slot and demand-prime identifiers
when putting the finite archived ledger into the fixed epoch types. -/
noncomputable section
namespace NativeFixedLedger

open NativeFixedProblem Finset PublicDependencyLedger
open scoped NumberField Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

section Reindex

variable {N : ℕ} {F R B S : Type*} {K Atom Probe Fixed : F → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)]

def reindex (D : Ledger N F R B K Atom Probe) (rows : R ↪ S) (atoms : (j : F) → Atom j ↪ Fixed j) :
    Ledger N F S B K Fixed Probe where
  fields := D.fields
  base := D.base
  offered := D.offered.map rows
  field j := NativeFixedProblem.reindex (D.field j) (atoms j)
  value := extend rows D.value 1
  rat := D.rat
  er r b := extend rows (fun k => D.er k b) 0 r
  ea r j i := extend rows (fun k => extend (atoms j) (D.ea k j) 0 i) 0 r

variable (D : Ledger N F R B K Atom Probe) (rows : R ↪ S) (atoms : (j : F) → Atom j ↪ Fixed j)

@[simp] theorem value_on (r : R) : (reindex D rows atoms).value (rows r) = D.value r := extend_image _ _ _ _

@[simp] theorem er_on (r : R) (b : B) : (reindex D rows atoms).er (rows r) b = D.er r b := by
  change extend rows (fun s => D.er s b) 0 (rows r) = D.er r b
  exact extend_image _ _ _ _

theorem ea_on (r : R) (j : F) :
    (reindex D rows atoms).ea (rows r) j = extend (atoms j) (D.ea r j) 0 := by
  funext i
  change extend rows (fun s => extend (atoms j) (D.ea s j) 0 i) 0 (rows r) =
    extend (atoms j) (D.ea r j) 0 i
  exact extend_image _ _ _ _

theorem identity_on (r : R) : (reindex D rows atoms).identity (rows r) ↔ D.identity r := by
  simp only [Ledger.identity, value_on, show (reindex D rows atoms).base = D.base from rfl,
    show (reindex D rows atoms).rat = D.rat from rfl, er_on, ea_on]
  have hf : (∏ j ∈ (reindex D rows atoms).fields, ∏ i ∈ ((reindex D rows atoms).field j).I,
      ((reindex D rows atoms).field j).x i ^ extend (atoms j) (D.ea r j) 0 i) =
      ∏ j ∈ D.fields, ∏ i ∈ (D.field j).I, (D.field j).x i ^ D.ea r j i := by
    apply Finset.prod_congr rfl
    intro j _
    exact atomProduct (D.field j) _ _
  rw [hf]

theorem retained_eq : (reindex D rows atoms).retained = D.retained.map rows := by
  ext s
  constructor
  · intro h
    obtain ⟨r,offered,rfl⟩ := mem_map.mp (mem_filter.mp h).1
    exact mem_map.mpr ⟨r, mem_filter.mpr ⟨offered, (identity_on D rows atoms r).mp (mem_filter.mp h).2⟩, rfl⟩
  · intro h
    obtain ⟨r,keep,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_map.mpr ⟨r,(mem_filter.mp keep).1,rfl⟩,
      (identity_on D rows atoms r).mpr (mem_filter.mp keep).2⟩

theorem bit_on (r : R) (key : Key F B Probe) :
    (reindex D rows atoms).bit (rows r) key = D.bit r key := by
  cases key with
  | rational b => simp only [Ledger.bit, er_on]
  | ideal j z =>
    simp only [Ledger.bit, ea_on]
    exact weighted_ideal (D.field j) _ _ _
  | probe j q =>
    simp only [Ledger.bit, ea_on]
    exact weighted_probe (D.field j) _ _ _

variable [∀j, Fintype (Probe j)]

theorem keys_eq : (reindex D rows atoms).keys = D.keys := by
  unfold Ledger.keys
  change D.base.image Key.rational ∪ D.fields.biUnion (fun j =>
    (SelectedFieldColumns.labels (NativeFixedProblem.reindex (D.field j) (atoms j))).image (Key.ideal j) ∪
      univ.image (Key.probe j)) = _
  simp only [sameLabels]

theorem live_eq : (reindex D rows atoms).live = D.live := by
  ext p
  simp only [Ledger.live, mem_filter, keys_eq, retained_eq, mem_map]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨s,⟨r,hr,rfl⟩,nonzero⟩
    exact ⟨r,hr,by simpa only [bit_on] using nonzero⟩
  · rintro ⟨r,hr,nonzero⟩
    exact ⟨rows r,⟨r,hr,rfl⟩,by simpa only [bit_on] using nonzero⟩

theorem check_map (T : Finset R) : (reindex D rows atoms).check (T.map rows) = D.check T := by
  unfold Ledger.check
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, retained_eq, live_eq, Finset.map_subset_map, Finset.sum_map, bit_on]

theorem prepared_at (j : F) (h : SelectedFieldColumns.Prepared (D.field j)) :
    SelectedFieldColumns.Prepared ((reindex D rows atoms).field j) :=
  NativeFixedProblem.prepared _ _ h

end Reindex

open NativeMixedLedger

abbrev RowKey (raw : ℕ) := Fin raw ⊕ ℕ
abbrev AtomKey (raw : ℕ) := RowKey raw × (ℕ × ℕ)

namespace Archive

variable {raw k : ℕ} (A : Archive raw k)

theorem indices_injective {α β : Type*} (l : List α) (key : α → β)
    (nodup : (l.map key).Nodup) : Function.Injective (fun (i : Fin l.length) => key (l.get i)) := by
  intro i j eq
  let i' : Fin (l.map key).length := ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
  let j' : Fin (l.map key).length := ⟨j.val, by simpa only [List.length_map] using j.isLt⟩
  have getEq : (l.map key).get i' = (l.map key).get j' := by
    simpa only [i',j',List.get_eq_getElem,List.getElem_map] using eq
  have same := (List.Nodup.get_inj_iff nodup).mp getEq
  exact Fin.ext (congrArg (fun t : Fin (l.map key).length => t.val) same)

def rowEmbed
    (privateUnique : (A.privateRows.map Prod.fst).Nodup)
    (pivotUnique : (A.pivotRows.map (fun p => p.1.1)).Nodup) : A.Row ↪ RowKey raw where
  toFun
    | .inl r => .inl (A.privateRows.get r).1
    | .inr r => .inr (A.pivotRows.get r).1.1
  inj' := by
    intro a b eq
    rcases a with a|a <;> rcases b with b|b
    · have same := indices_injective A.privateRows Prod.fst privateUnique (Sum.inl.inj eq)
      exact congrArg Sum.inl same
    · cases eq
    · cases eq
    · have same := indices_injective A.pivotRows (fun p => p.1.1) pivotUnique (Sum.inr.inj eq)
      exact congrArg Sum.inr same

def atomEmbed (rows : A.Row ↪ RowKey raw) (j : FieldSlot k) : A.Atom j ↪ AtomKey raw where
  toFun i := (rows i.1,i.2.1.val,i.2.2.val)
  inj' := by
    rintro ⟨r,w,x⟩ ⟨s,v,y⟩ eq
    have same : r=s := rows.injective (congrArg Prod.fst eq)
    subst s
    have word : w=v := Fin.ext (congrArg (fun u : AtomKey raw => u.2.1) eq)
    subst v
    have atom : x=y := Fin.ext (congrArg (fun u : AtomKey raw => u.2.2) eq)
    subst y
    rfl

def fixed {N : ℕ} [NeZero N] (F : Family N k) (privateValue : Fin raw → ZMod N)
    (privateUnique : (A.privateRows.map Prod.fst).Nodup)
    (pivotUnique : (A.pivotRows.map (fun p => p.1.1)).Nodup) :
    Ledger N (FieldSlot k) (RowKey raw) FifthSignedSourceWord.RationalKey
      F.K (fun _ => AtomKey raw) F.Probe :=
  NativeFixedLedger.reindex (A.ledger F privateValue) (rowEmbed A privateUnique pivotUnique)
    (atomEmbed A (rowEmbed A privateUnique pivotUnique))

theorem pivot_exponent {N : ℕ} [NeZero N] (F : Family N k) (value : Fin raw → ZMod N)
    (pu : (A.privateRows.map Prod.fst).Nodup)
    (au : (A.pivotRows.map (fun p => p.1.1)).Nodup)
    (i : Fin A.pivotRows.length) (once : (A.pivotRows.get i).1.2 = 1)
    (key : FifthSignedSourceWord.RationalKey) :
    (fixed A F value pu au).er (.inr (A.pivotRows.get i).1.1) key =
      PrintedPublicMatrixLayout.exponentVector
        (((A.pivotRows.get i).2.2.map
          (FifthSignedSourceWord.correction (slotID (some (A.pivotRows.get i).2.1)))).flatten) key := by
  change (fixed A F value pu au).er (rowEmbed A pu au (.inr i)) key = _
  rw [show (fixed A F value pu au).er (rowEmbed A pu au (.inr i)) key =
    (A.ledger F value).er (.inr i) key from er_on _ _ _ _ _]
  unfold NativeMixedLedger.Archive.ledger NativeMixedLedger.Archive.sparse
    NativeMixedLedger.Archive.record NativeMixedLedger.Archive.origin NativePhysicalExponents.sparse
  simp only [NativePhysicalExponents.entries, once, Nat.cast_one, one_mul, Prod.mk.eta,
    List.map_id', List.append_nil]

end Archive
end NativeFixedLedger
