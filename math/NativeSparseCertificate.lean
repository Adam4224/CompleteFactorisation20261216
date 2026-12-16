module

public import NativeIdealSupport

@[expose] public section

/-! Astra 6.2. Sparse certificate contributions are computed from each
physical row, without scanning the field's other retained atoms. -/
noncomputable section
namespace NativeSparseCertificate

open NativeMixedLedger NativeFixedLedger NativeSparseIdealEntries NativePrintedExtras
open Finset PublicDependencyLedger
open FifthSignedSourceWord (RationalKey)
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

variable {N raw k : ℕ} [NeZero N] (A : Archive raw k) (F : Family N k)

def rational (r : A.Row) : List (MatrixKey F×ZMod 2) :=
  (A.sparse r).support.toList.map (fun b => (.certificate (.rational b),A.sparse r b))

def ideal (r : A.Row) : List (MatrixKey F×ZMod 2) :=
  (NativeIdealSupport.entries A F r (A.origin r)).map
    (fun z => (.certificate (.ideal (A.origin r) z.1),z.2))

def probeValue (r : A.Row) (q : F.Probe (A.origin r)) :=
  PrivatePhysicalColumns.rowColumn (A.record r) (fun W => (W.map (fun a =>
    (NativeRowColumns.probeWeight (F.proposal (A.origin r)) (F.probes (A.origin r) q) a : ZMod 2))).sum)

def probe (r : A.Row) : List (MatrixKey F×ZMod 2) :=
  List.ofFn (fun q : F.Probe (A.origin r) => (.certificate (.probe (A.origin r) q),probeValue A F r q))

def row (r : A.Row) (pu : (A.privateRows.map Prod.fst).Nodup)
    (au : (A.pivotRows.map (fun p => p.1.1)).Nodup) : List (MatrixKey F×ZMod 2) :=
  rational A F r ++ ideal A F r ++ probe A F r ++ emittedNorm F (A.record r) ++ emittedTail A F r pu au

theorem rational_at (r : A.Row) (b : RationalKey) :
    atKey (rational A F r) (.certificate (.rational b)) = (A.sparse r b : ZMod 2) := by
  unfold rational atKey
  rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ diff
    simp [Function.comp_apply,diff]
  · intro no
    simp [Finsupp.notMem_support_iff.mp no]

private def idealEmbed (j : FieldSlot k) : SelectedFieldColumns.Label ↪ MatrixKey F where
  toFun z := .certificate (.ideal j z)
  inj' := by
    intro a b h
    have eq := PrintedPublicMatrixLayout.Key.certificate.inj h
    exact (Key.ideal.inj eq).2

theorem ideal_at (r : A.Row) (z : SelectedFieldColumns.Label) :
    atKey (ideal A F r) (.certificate (.ideal (A.origin r) z)) =
      atKey (NativeIdealSupport.entries A F r (A.origin r)) z :=
  map_key (idealEmbed F (A.origin r)) _ _

theorem probe_at (r : A.Row) (q : F.Probe (A.origin r)) :
    atKey (probe A F r) (.certificate (.probe (A.origin r) q)) = probeValue A F r q := by
  unfold probe atKey
  rw [List.map_ofFn,List.sum_ofFn,Finset.sum_eq_single q]
  · simp
  · intro s _ different
    have inequality : (PrintedPublicMatrixLayout.Key.certificate
        (PublicDependencyLedger.Key.probe (A.origin r) s) : MatrixKey F) ≠ .certificate (.probe (A.origin r) q) := by
      intro eq
      have cert := PrintedPublicMatrixLayout.Key.certificate.inj eq
      exact different (eq_of_heq (Key.probe.inj cert).2)
    exact if_neg inequality
  · simp

end NativeSparseCertificate
