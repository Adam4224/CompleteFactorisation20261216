module

public import BitTapePickFair
public import BitYSparseScheduled
public import BitYBackendFinish

@[expose] public section

/-! Recover the sparse pattern directly from the resident chart.
This requires no well-formedness condition on input words. The odd
multiplicity filter never emits the same key twice, and the lookup of
a column cannot identify two distinct emitted keys. -/
noncomputable section
namespace BitTape.Pick.Live
open BitYBackend (Call Final Rate Cost)
open BitSparseResidentLayout (archiveFlags archiveSupports)
open BitSparseLiveReserve (Mounted fromSupports)
open BitSparseCost (front back)
open SparseSupportTranspose (Table columns)
open SparseSequentialProducts (edges)
open SparsePrintedIteration (Pattern)
open NativeMixedLedger (Archive)
open LateAuxiliarySchedule (base)
open BitPrivateInitializedSlot (raw)
open BitTape.Pass (weight)
open _root_.Filter
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 50000
variable {m n k N : ℕ}

theorem unique_lookup {X : Type} {code : X → ℕ} (inj : Function.Injective code)
    (cs : Fin n → ℕ) (xs : List X) (nd : xs.Nodup) :
    (xs.filterMap (fun x=>SparseOrderedColumns.lookup cs (code x))).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp nd
    rw [List.filterMap_cons]
    cases e : SparseOrderedColumns.lookup cs (code x) with
    | none => exact ih h.2
    | some i =>
      refine List.nodup_cons.mpr ⟨?_,ih h.2⟩
      intro hi
      obtain ⟨y,mem,eq⟩ := List.mem_filterMap.mp hi
      have xy := inj ((SparseOrderedColumns.lookup_sound cs _ e).symm.trans
        (SparseOrderedColumns.lookup_sound cs _ eq))
      exact h.1 (xy.symm ▸ mem)

theorem unique_supports {X : Type} {code : X → ℕ} (inj : Function.Injective code)
    (xs : List (List X)) (nd : ∀ row∈xs, row.Nodup) (i : Fin m) :
    (LatePublicSparseErasure.supports code xs m i).Nodup := by
  unfold LatePublicSparseErasure.supports
  apply unique_lookup inj
  simp only [List.getElem?_toArray]
  cases eq : xs[i.val]? with
  | none => exact List.nodup_nil
  | some row => exact nd _ (List.mem_of_getElem? eq)

def Proper (c : Mounted m n) :=
  (∀ i,(c.forward.get i).Nodup) ∧ c.backward=columns c.forward.get

theorem proper (x : Call k N) : Proper x.chart.2 := by
  unfold Call.chart
  rw [BitFlagMountedCall.build_value,BitMountArchive.reached_value]
  refine ⟨fun i=>?_,rfl⟩
  rw [fromSupports,BitSparseIndexed.get_tabulate]
  apply unique_supports (RetainedColumnCodes.injective x.F.probeCount)
  intro row hr
  rw [archiveFlags,LiteralPublicFlags.flags,List.mem_append] at hr
  rcases hr with h|h <;>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h <;>
    exact SparseParityRuns.flags_nodup _ _

def matrix (c : Mounted m n) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j=>if j∈c.forward.get i then 1 else 0

def pattern (c : Mounted m n) (h : Proper c) : Pattern (matrix c) where
  rowOrder := finCongr (Fintype.card_fin m).symm
  colOrder := finCongr (Fintype.card_fin n).symm
  row := c.forward.get
  col := c.backward.get
  rowDistinct := h.1
  colDistinct j := by rw [h.2]; exact SparseSupportTranspose.column_nodup _ h.1 j
  rowSupport i j := by simp [matrix]
  colSupport i j := by rw [h.2,SparseSupportTranspose.column_member _ h.1]; simp [matrix]

theorem recode {m' n' : ℕ} (hm : m'=m) (hn : n'=n) (f : Fin m → List (Fin n)) :
    edges (fun i : Fin m' => (f (finCongr hm i)).map (finCongr hn.symm)) = edges f := by
  subst m'
  subst n'
  simp [finCongr]

theorem forward (c : Mounted m n) (h : Proper c) :
    edges (front (pattern c h)).get = edges c.forward.get := by
  rw [front,BitSparsePublic.edges_tabulate]
  exact recode (Fintype.card_fin _) (Fintype.card_fin _) _

theorem backward (c : Mounted m n) (h : Proper c) :
    edges (back (pattern c h)).get = edges c.backward.get := by
  rw [back,BitSparsePublic.edges_tabulate]
  exact recode (Fintype.card_fin _) (Fintype.card_fin _) _

def actual (x : Call k N) := pattern x.chart.2 (proper x)
theorem sparsity (x : Call k N) : weight (front (actual x)) ≤ x.chart.2.visits := by
  rw [weight,actual,forward,x.chart.2.counted]
  exact Nat.le_add_right _ _

end BitTape.Pick.Live
#print axioms BitTape.Pick.Live.sparsity
