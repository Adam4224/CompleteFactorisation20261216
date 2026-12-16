module

public import BitTapeSparseProduct

@[expose] public section

/-! Exact frame counts for a sparse product, including all delimiters.
Column and row keys use w digits, and a scalar has k coefficients. -/
namespace BitTape.Sparse
open SparseSequentialJoin SparseSequentialProducts
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open BitSparseIndexed (keyed keyed_length multiply multiply_value)
variable {m n w k : ℕ} {V : Type}

theorem length_block (d r : ℕ) (xs : List Row) (width : ∀ x∈xs, x.2.length = k) :
    (block d r xs).length = xs.length * (r+d+k+3) := by
  induction xs with
  | nil => simp [block]
  | cons x xs ih =>
    have h := ih fun t mem=>width t (List.mem_cons_of_mem _ mem)
    change (stage d r x ++ block d r xs).length = _
    rw [List.length_append,length_stage,width x List.mem_cons_self,h,List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem length_staged (d r : ℕ) (xs : List (ℕ × V)) (f : V → List Bool)
    (width : ∀ v, (f v).length = k) :
    (block d r (payloads f xs)).length = xs.length * (r+d+k+3) := by
  rw [length_block d r _ (k:=k),length_payloads]
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact width p.2

theorem input_length (w : ℕ) (xs : List (ℕ × Code k)) :
    (input w (payloads encode xs)).length = xs.length * (w+k+3) :=
  length_staged 0 w xs encode length_encode

theorem output_length (w : ℕ) (xs : List (ℕ × Code k)) :
    (output w (payloads encode xs)).length = xs.length * (w+k+3) := by
  simpa only [output,Nat.zero_add] using length_staged w 0 xs encode length_encode

theorem edge_length (d r : ℕ) (es : List (ℕ × ℕ)) :
    (block d r (payloads (fun i=>low i (r+d)) es)).length = es.length * (r+d+(r+d)+3) :=
  length_staged d r es _ (fun i=>digits_length i 0 (r+d))

theorem sorted_edge_length (w : ℕ) (es : List (ℕ × ℕ)) :
    (output w (payloads (fun i=>low i w) (sortedEdges es))).length =
      es.length * (w+w+3) := by
  simpa only [output,Nat.zero_add,sortedEdges,List.length_mergeSort] using edge_length w 0 (sortedEdges es)

theorem keyed_fit (v : Table n (Code k)) (fit : n ≤ 2^w) :
    ∀ x∈payloads encode (keyed v), x.1 < 2^w ∧ x.2.length ≤ k := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact ⟨(keyed_bounds v a ha).trans_le fit, (length_encode a.2).le⟩

theorem edge_fit (support : Table m (List (Fin n))) (fit : n ≤ 2^w) :
    ∀ e∈sortedEdges (edges support.get), e.1 < 2^w :=
  fun e he=>(ordered_bounds support e he).1.trans_le fit

theorem zeros_length (w m k : ℕ) :
    (input w (payloads encode (zeros (V:=Code k) m))).length = m * (w+k+3) := by
  rw [input_length]
  simp only [zeros, List.length_map, List.length_range]

theorem zeros_payload (m k : ℕ) :
    payloads encode (zeros (V:=Code k) m) =
      (List.range m).map (fun i=>(i,List.replicate k false)) := by
  simp [zeros,payloads,List.map_map,Function.comp_def]

variable (support : Table m (List (Fin n))) (v : Table n (Code k))

/-- Exact output from merging prepared edges and vector entries. -/
theorem merge_payloads :
    let es := sortedEdges (edges support.get)
    let xs := payloads encode (keyed v)
    merge (es.length+xs.length) es xs =
      payloads encode (stream (edges support.get) (keyed v)) := by
  dsimp only
  rw [length_payloads,stream,payloads_merge]

/-- The merge output followed by the seeded empty rows is the next sort input. -/
theorem input_contributions (w : ℕ) :
    let es := sortedEdges (edges support.get)
    let xs := payloads encode (keyed v)
    input w (merge (es.length+xs.length) es xs) ++
      input w (payloads encode (zeros (V:=Code k) m)) =
    input w (payloads encode (contributions support v)) := by
  dsimp only
  rw [merge_payloads,contributions,payloads_append]
  exact List.flatMap_append.symm

theorem sorted_fit (fit : m ≤ 2^w) :
    ∀ a∈radix w (contributions support v), a.1 < 2^w :=
  fun a ha => (contributions_bounds support v a ((radix_perm w _).subset ha)).trans_le fit

theorem input_stream_length (w : ℕ) :
    (input w (payloads encode (stream (edges support.get) (keyed v)))).length =
      (edges support.get).length * (w+k+3) := by
  rw [input_length,length_stream]

theorem contributions_length (w : ℕ) :
    (input w (payloads encode (contributions support v))).length =
      ((edges support.get).length + m) * (w+k+3) := by
  rw [input_length,length_contributions]

theorem sorted_length (w : ℕ) :
    (output w (radix w (payloads encode (contributions support v)))).length =
      ((edges support.get).length + m) * (w+k+3) := by
  rw [←payloads_radix,output_length,length_radix,length_contributions]

theorem result_length (w : ℕ) :
    (output w (payloads encode (keyed (multiply support v).1))).length =
      m * (w+k+3) := by
  rw [output_length,keyed_length]

end BitTape.Sparse
#print axioms BitTape.Sparse.input_contributions
#print axioms BitTape.Sparse.sorted_length
