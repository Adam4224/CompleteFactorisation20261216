module

public import NativeFixedLedger

@[expose] public section

/-! Astra 6.2. The computed field problems of the mixed ledger satisfy
their full setup predicates, using only certificates of consumed words. -/
noncomputable section
namespace NativeMixedPrepared

open NativeMixedLedger NativeInitializedField NativeRetainedField
open NativeProbeHeight NativeReturnedBox
open MainReturnedNormFactors (ValidNorm)
open Polynomial Finset
open scoped NumberField Classical BigOperators
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

namespace Family
variable {N k : ℕ} (F : Family N k)

def width : FieldSlot k → ℕ
  | none => mainWidth N
  | some _ => NativeAuxiliaryBox.sourceWidth N

def height (j : FieldSlot k) := printedNormHeight (F.proposal j) (width (N:=N) j)

structure Guards : Prop where
  denominators : ∀ j, IsUnit ((F.proposal j).Q : ZMod N)
  leading : ∀ j, IsUnit ((F.proposal j).A : ZMod N)
  derivative : ∀ j, IsUnit (aeval (F.proposal j).m (derivative (F.proposal j).f))

structure ProbeBook where
  precision : FieldSlot k → ℕ
  minimum : ∀ j, 10 ≤ precision j
  large : ∀ j, ProbeClassAllowance.bits (2 * height F j) ≤ precision j
  returned : ∀ j q, ∃ s ∈ ProbePopulation.trials (ProbePrintedWindow.xNat (precision j)) (F.level j+2),
    ProbePopulation.proposal (ProbeRootEnumeration.roots (F.proposal j).f) s = some (F.probes j q)

theorem ProbeBook.prime_large (T : ProbeBook F) (j : FieldSlot k) (q : F.Probe j) :
    height F j < (F.probes j q).p :=
  (ProbePrintedWindow.smaller_than_window (T.minimum j) (T.large j)).trans
    ((mem_Ioc.mp (NativePhysicalPrepared.probe_band (F.proposal j) (T.returned j q))).1)

end Family

namespace Archive
variable {N raw k : ℕ} (A : Archive raw k) (F : Family N k)

/-- A checked row needs every probe to avoid the atom's norm. The
printed box and a direct bound on the actual probe are two ways to
supply this fact. -/
def separated (r : A.Row) : Prop :=
  ∀w∈A.record r,∀a∈w.2,∀_T : Family.ProbeBook F,∀q : F.Probe (A.origin r),
    FieldIncidences.norm (F.proposal (A.origin r)).form a.point < (F.probes (A.origin r) q).p

theorem separatedOfBox (r : A.Row)
    (box : ∀w∈A.record r,∀a∈w.2,Box (Family.width (N:=N) (A.origin r)) a.point) :
    separated A F r := by
  intro w hw a ha T q
  have b:=box w hw a ha
  exact (norm_le (F.proposal (A.origin r)) _ a.point b.1 b.2).trans_lt (Family.ProbeBook.prime_large F T _ q)

structure RowData (r : A.Row) (target : ZMod N) : Prop where
  identity : PrivateWordProduct.value N (F.proposal (A.origin r)).Q (F.proposal (A.origin r)).r
    (A.record r) = target
  unitAtoms : PrivateWordProduct.units N (F.proposal (A.origin r)).Q (F.proposal (A.origin r)).r (A.record r)
  normAtoms : ∀ w ∈ A.record r, ∀ a ∈ w.2, ValidNorm (F.proposal (A.origin r)).form a
  probeSafe : separated A F r
  rough : ∀ w ∈ A.record r, ∀ a ∈ w.2, ∀ pe ∈ a.rational, pe.1.Prime ∧ ¬pe.1∣N

theorem atom_source (j : FieldSlot k) (i : A.Atom j) :
    A.origin i.1 = j ∧ ∃ w ∈ A.record i.1, A.atomAt j i ∈ w.2 := by
  let w := (A.fieldRecord j i.1).get i.2.1
  have inside : w ∈ A.fieldRecord j i.1 := List.get_mem _ ⟨_,i.2.1.isLt⟩
  have active : A.origin i.1 = j := by
    by_contra notThis
    have empty : A.fieldRecord j i.1 = [] := if_neg notThis
    rw [empty] at inside
    simp at inside
  exact ⟨active, w, (if_pos active : A.fieldRecord j i.1 = A.record i.1) ▸ inside,
    List.get_mem _ ⟨_,i.2.2.isLt⟩⟩

theorem all_prepared [NeZero N] (G : Family.Guards F) (T : Family.ProbeBook F)
    (privateValue : Fin raw → ZMod N)
    (rows : ∀ r, RowData A F r (A.target privateValue r)) (j : FieldSlot k) :
    SelectedFieldColumns.Prepared (A.fieldProblem F j) := by
  refine NativeRetainedField.prepared (F.proposal j) Finset.univ (A.atomAt j) (NativePhysicalPrepared.keep (F.bad j))
    (F.probes j) (G.denominators j) (G.leading j) (G.derivative j) ?_ ?_ ?_ ?_
  · intro i _
    obtain ⟨field,w,mem,a⟩ := atom_source A j i
    have known := (rows i.1).normAtoms w mem _ a
    rw [field] at known
    exact known
  · intro i _
    obtain ⟨field,w,mem,a⟩ := atom_source A j i
    have known := (rows i.1).unitAtoms w mem _ a
    rw [field] at known
    exact known
  · intro q
    exact (leading_le (F.proposal j) _).trans_lt (Family.ProbeBook.prime_large F T j q)
  · intro q i _
    obtain ⟨field,w,mem,a⟩ := atom_source A j i
    have known := (rows i.1).probeSafe w mem _ a T
    rw [field] at known
    exact known q

theorem certified_row [NeZero N] (G : Family.Guards F)
    (privateValue : Fin raw → ZMod N)
    (rows : ∀ r, RowData A F r (A.target privateValue r)) (r : A.Row) :
    (A.ledger F privateValue).identity r ∧
      ((A.ledger F privateValue).value r : ZMod N) = A.target privateValue r :=
  A.row_certificate F privateValue r (G.denominators (A.origin r)) (rows r).unitAtoms (rows r).rough (rows r).identity

theorem fixed_prepared [NeZero N] (G : Family.Guards F) (T : Family.ProbeBook F)
    (privateValue : Fin raw → ZMod N) (rows : ∀ r, RowData A F r (A.target privateValue r))
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup)
    (j : FieldSlot k) : SelectedFieldColumns.Prepared ((NativeFixedLedger.Archive.fixed A F privateValue pu au).field j) :=
  NativeFixedLedger.prepared_at _ _ _ _ (all_prepared A F G T privateValue rows j)

theorem verified_output [NeZero N] [Nontrivial (ZMod N)]
    (G : Family.Guards F) (T : Family.ProbeBook F) (privateValue : Fin raw → ZMod N)
    (rows : ∀ r, RowData A F r (A.target privateValue r))
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup)
    (usable : ∀ j, SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f (F.proposal j).A
      (NativePhysicalPrepared.keep (F.bad j)) (F.probes j))
    (sel : Finset (NativeFixedLedger.RowKey raw))
    (ok : (NativeFixedLedger.Archive.fixed A F privateValue pu au).check sel = true) :
    let D := NativeFixedLedger.Archive.fixed A F privateValue pu au
    D.output sel = some (D.candidate sel) ∧ (D.candidate sel)^2 = D.target sel := by
  let D := NativeFixedLedger.Archive.fixed A F privateValue pu au
  have fine := D.certified sel ok (fun j _ => fixed_prepared A F G T privateValue rows pu au j)
    (fun j _ => usable j)
  exact ⟨fine.1,fine.2.1⟩

end Archive
end NativeMixedPrepared
