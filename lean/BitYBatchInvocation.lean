module

public import BitYBatchRun
public import BitYBatchFits
public import BitYTransfer

@[expose] public section

/-! Lift the concrete batched path into the factor-valued, charged
invocation used by the Y transfer. -/
namespace BitYBatch

open BitXHeap BitXCode BitXInterface Filter

theorem invocation_batch {p : T} {N k B E f : ℕ}
    (fits : ∀ n ≤ E, bound p N k B n ≤ f) :
    BitYTransfer.Batch p k B E (BitXHeap.invocation (program p) N (pack k B) f) := by
  intro w d n length counted cost rest
  have safe : Safe N d.val := d.property
  obtain ⟨tr,path,bits,paid⟩ := successful_path length counted safe
  exact ⟨tr,BitXHeap.completes (program p) N (pack k B) f
    (a := some d) path (by rw [bits]),paid.trans (fits n cost)⟩

theorem eventually_batch (p : T) {k : ℕ} (late : 15 ≤ k) :
    ∀ᶠ N : ℕ in atTop, BitYTransfer.Batch p k (BitYCutoff.g k N) (BitYCutoff.g k N)
      (BitYCutoff.scheduled (program p) (fun k N => pack k (BitYCutoff.g k N)) N k) := by
  filter_upwards [BitYBatchFits.bound_fits late (BitXCursor.Heap.mountOps p).length] with N fits
  exact invocation_batch fits

end BitYBatch

set_option linter.hashCommand false in
#print axioms BitYBatch.eventually_batch
