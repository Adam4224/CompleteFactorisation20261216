module

public import NativeFixedLedger
public import FifthSourcePublicRow
public import PrivatePhysicalColumns

@[expose] public section

/-! Astra 6.2. Read each ledger column from the words of that single row.
An atom in another row or field contributes zero. -/
noncomputable section
namespace NativeRowColumns

open NativeInitializedField NativeMixedLedger NativeRetainedField
open Finset PublicDependencyLedger
open MainInternalRequestLoop (Atom Word)
open MainReturnedNormFactors (ValidNorm)
open PrivatePhysicalColumns (rowColumn)
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

variable {N raw k : ℕ} (A : Archive raw k) (F : Family N k)

private theorem row_index (ws : PrivateWordProduct.Records) (weight : Atom→ℕ) :
    (∑ i : RecordIndex ws, (weight (recordAtom ws i):ZMod 2)*(recordMultiplicity ws i:ZMod 2)) =
      rowColumn ws (fun W => (W.map (fun a => (weight a:ZMod 2))).sum) := by
  rw [← univ_sigma_univ, Finset.sum_sigma, rowColumn, ← Fin.sum_univ_fun_getElem]
  apply sum_congr rfl
  intro i _
  simp only [recordAtom, recordMultiplicity, ← Finset.sum_mul]
  rw [mul_comm]
  exact congrArg (fun x : ZMod 2 => ((ws.get i).1.2:ZMod 2)*x)
    (Fin.sum_univ_fun_getElem (ws.get i).2 (fun a => (weight a:ZMod 2)))

private theorem local_weight [NeZero N] (r : A.Row) (j : FieldSlot k) (weight : Atom→ℕ)
    (w : A.Atom j → ℕ) (consistent : ∀i, w i = weight (A.atomAt j i)) :
    SelectedColumnParity.row (A.fieldProblem F j).I w (A.exponent r j) =
      rowColumn (A.fieldRecord j r) (fun W => (W.map (fun a => (weight a:ZMod 2))).sum) := by
  unfold SelectedColumnParity.row
  change (∑ i : A.Atom j, (w i : ZMod 2) * (A.exponent r j i : ZMod 2)) = _
  rw [← univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single r]
  · simp only [consistent, NativeMixedLedger.Archive.atomAt, NativeMixedLedger.Archive.exponent, if_pos rfl, Int.cast_natCast]
    exact row_index _ _
  · intro s _ different
    simp only [NativeMixedLedger.Archive.exponent,if_neg different,Int.cast_zero,mul_zero,Finset.sum_const_zero]
  · simp

def idealWeight {N n : ℕ} (P : Proposal N n) (q : ℕ) (s : ZMod q) (a : Atom) : ℕ :=
  if (a.point.2:ZMod q)≠0 ∧ (a.point.1:ZMod q)=(a.point.2:ZMod q)*s then
    (FieldIncidences.norm P.form a.point).factorization q else 0

def probeWeight {N n : ℕ} (P : Proposal N n) (probe : SignedCertificates.Probe P.f) (a : Atom) : ℕ :=
  if probe.symbol ((a.point.1 : ZMod probe.p) - (a.point.2 : ZMod probe.p)*probe.r) = -1 then 1 else 0

theorem ideal_list [NeZero N] (value : Fin raw → ZMod N) (r : A.Row) (j : FieldSlot k)
    (q : ℕ) (s : ZMod q) :
    (A.ledger F value).bit r (.ideal j ⟨q,s⟩) =
      rowColumn (A.fieldRecord j r) (fun W => FifthSourcePublicRow.publicColumn (F.proposal j).form W q s) := by
  let P := F.proposal j
  have h := local_weight A F r j (idealWeight P q s)
    (SelectedFieldColumns.idealWeight (A.fieldProblem F j) ⟨q,s⟩)
    (by
      intro i
      let a := A.atomAt j i
      have norm : SelectedFieldColumns.normN (A.fieldProblem F j) i = FieldIncidences.norm P.form a.point :=
        congrArg Int.natAbs (P.signedNorm a.point)
      unfold SelectedFieldColumns.idealWeight
      rw [norm]
      simp only [SelectedFieldColumns.slope, NativeMixedLedger.Archive.fieldProblem,
        NativeRetainedField.problem, GuardedPublicDependency.RawField.problem, NativeRetainedField.raw,
        Int.cast_natCast]
      rfl)
  refine h.trans ?_
  unfold rowColumn FifthSourcePublicRow.publicColumn
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  apply congrArg (fun x : ZMod 2 => (w.1.2:ZMod 2)*x)
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold idealWeight
  have matchNorm := P.signedNorm a.point
  change ((PhysicalPublicPolynomial.polynomial P.form).scaleRoots (a.point.2:ℤ)).eval (a.point.1:ℤ) =
    FieldIncidences.evaluation P.form a.point at matchNorm
  dsimp only [P] at matchNorm
  simp only [P, matchNorm, FieldIncidences.norm]
  split_ifs <;> first | rfl | simp

theorem ideal_report [NeZero N] (value : Fin raw → ZMod N) (r : A.Row) (j : FieldSlot k)
    (q : ℕ) (s : ZMod q) (prime : q.Prime) (leading : ((F.proposal j).A : ZMod q) ≠ 0)
    (verified : ∀ w ∈ A.fieldRecord j r, ∀ a ∈ w.2, ValidNorm (F.proposal j).form a) :
    (A.ledger F value).bit r (.ideal j ⟨q,s⟩) =
      rowColumn (A.fieldRecord j r) (fun W => MainWordIdealParity.word W q s) := by
  rw [ideal_list]
  unfold rowColumn
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  change (w.1.2:ZMod 2) * FifthSourcePublicRow.publicColumn (F.proposal j).form w.2 q s =
    (w.1.2:ZMod 2) * MainWordIdealParity.word w.2 q s
  rw [FifthSourcePublicRow.publicColumn_eq _ _ _ _ prime leading (verified w hw),
    FifthSourcePublicRow.numericalColumn_eq _ _ _ _ (verified w hw)]

theorem probe_list [NeZero N] (value : Fin raw → ZMod N) (r : A.Row) (j : FieldSlot k)
    (q : F.Probe j) :
    (A.ledger F value).bit r (.probe j q) =
      rowColumn (A.fieldRecord j r) (fun W => (W.map (fun a =>
        (probeWeight (F.proposal j) (F.probes j q) a : ZMod 2))).sum) := by
  apply local_weight
  intro i
  change SelectedFieldColumns.probeWeight (A.fieldProblem F j) q i = _
  simp only [SelectedFieldColumns.probeWeight, NativeMixedLedger.Archive.fieldProblem,
    NativeRetainedField.problem, GuardedPublicDependency.RawField.problem, NativeRetainedField.raw,
    probeWeight]
  let probe := F.probes j q
  let a := A.atomAt j i
  have cast (x : ℕ) : ((x : ℤ) : ZMod probe.p) = (x : ZMod probe.p) := Int.cast_natCast _
  apply ite_cond_congr
  exact congrArg₂ (fun x y : ZMod probe.p => probe.symbol (x - y * probe.r) = -1)
    (cast a.point.1) (cast a.point.2)

theorem fixed_ideal_report [NeZero N] (value : Fin raw → ZMod N) (r : A.Row) (j : FieldSlot k)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p => p.1.1)).Nodup)
    (q : ℕ) (s : ZMod q) (prime : q.Prime) (leading : ((F.proposal j).A : ZMod q) ≠ 0)
    (verified : ∀ w ∈ A.fieldRecord j r, ∀ a ∈ w.2, ValidNorm (F.proposal j).form a) :
    (NativeFixedLedger.Archive.fixed A F value pu au).bit (NativeFixedLedger.Archive.rowEmbed A pu au r)
      (.ideal j ⟨q,s⟩) = rowColumn (A.fieldRecord j r) (fun W => MainWordIdealParity.word W q s) :=
  (NativeFixedLedger.bit_on _ _ _ _ _).trans (ideal_report A F value r j q s prime leading verified)

theorem fixed_probe_list [NeZero N] (value : Fin raw → ZMod N) (r : A.Row) (j : FieldSlot k)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p => p.1.1)).Nodup)
    (q : F.Probe j) :
    (NativeFixedLedger.Archive.fixed A F value pu au).bit (NativeFixedLedger.Archive.rowEmbed A pu au r)
      (.probe j q) = rowColumn (A.fieldRecord j r) (fun W => (W.map (fun a =>
        (probeWeight (F.proposal j) (F.probes j q) a : ZMod 2))).sum) :=
  (NativeFixedLedger.bit_on _ _ _ _ _).trans (probe_list A F value r j q)

end NativeRowColumns
