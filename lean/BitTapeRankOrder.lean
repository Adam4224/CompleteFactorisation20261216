module

public import BitTapeRankWalk
public import BitTapeOrder
public import BitMountColumns

@[expose] public section

/-! A stable sort by row restores exactly the chronological traversal
when flags of each row were enumerated in increasing code order. -/
namespace BitTape.Rank
open BitTape.Zero (bump bump_low)
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

variable {w : ℕ} {es : List Edge}
def Ordered (es : List Edge) :=
  es.Pairwise (fun a b=>a.1≤b.1 ∧ (a.1=b.1 → a.2≤b.2))
def Fit (w : ℕ) (es : List Edge) := ∀ e∈es,e.1<2^w ∧ e.2<2^w
def byCode (w : ℕ) (es : List Edge) := radix w (es.map Prod.swap)
def order (es : List Edge) := SparseOrderedColumns.ordered id (es.map Prod.snd)
def tag (K : List ℕ) (e : Edge) : Edge := (e.2,K.idxOf e.1)
def withRank (es : List Edge) := es.map (fun e => (e.1,(order es).idxOf e.2))

theorem sorted (f : Fit w es) : (byCode w es).Pairwise (fun a b=>a.1≤b.1) := by
  apply radix_pairwise
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact (f a ha).2

theorem fit_sort (f : Fit w es) : Fit w (byCode w es) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((radix_perm w (es.map Prod.swap)).subset he)
  exact ⟨(f a ha).2,(f a ha).1⟩

theorem ordered_keys (f : Fit w es) : ks (byCode w es) = order es := by
  have h : (byCode w es).map Prod.fst=(es.map Prod.snd).mergeSort (· ≤ ·) := by
    unfold byCode
    rw [radix_eq_mergeSort]
    · rw [List.map_mergeSort (s:=fun a b : ℕ => decide (a≤b)) ?_]
      · rw [List.map_map]; rfl
      · intros; rfl
    · intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact (f a ha).2
  rw [ks,h]
  rfl

theorem strict_row (f : Fit w es) (h : Ordered es) (k : ℕ) :
    (byCode w es).filter (fun e=>e.2==k) = (es.map Prod.swap).filter (fun e=>e.2==k) := by
  have a := (radix_perm w (es.map Prod.swap)).filter (fun e => e.2==k)
  have o : ((es.map Prod.swap).filter (fun e=>e.2==k)).Pairwise (fun a b=>a.1≤b.1) := by
    have t : (es.map Prod.swap).Pairwise (fun a b=> a.2=b.2 → a.1≤b.1) := by
      rw [List.pairwise_map]
      exact h.imp (fun z=>z.2)
    apply (t.filter _).imp_of_mem
    intro a b ha hb v
    exact v ((beq_iff_eq.mp (List.mem_filter.mp ha).2).trans
      (beq_iff_eq.mp (List.mem_filter.mp hb).2).symm)
  apply List.Perm.eq_of_pairwise _ ((sorted f).filter _) o a
  intro x y hx hy le ge
  exact Prod.ext (le.antisymm ge) ((beq_iff_eq.mp (List.mem_filter.mp hx).2).trans
    (beq_iff_eq.mp (List.mem_filter.mp hy).2).symm)

theorem restored (f : Fit w es) (h : Ordered es) :
    radix w ((byCode w es).map (tag (order es))) = withRank es := by
  let Z := (byCode w es).map (tag (order es))
  have p : Z.Perm (withRank es) := by
    have a := (radix_perm w (es.map Prod.swap)).map (tag (order es))
    rw [List.map_map] at a
    exact a
  have l : (withRank es).Pairwise (fun a b=>a.1≤b.1) := by
    rw [withRank,List.pairwise_map]
    exact h.imp (fun z=>z.1)
  have fit : ∀ e∈Z,e.1<2^w := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (p.subset he)
    exact (f a ha).1
  apply eq_of_sorted_fibers ((radix_perm w Z).trans p) (radix_pairwise fit) l
  intro k
  rw [radix_filter,List.filter_map]
  change ((byCode w es).filter (fun e=>e.2==k)).map (tag (order es))=_
  have a : (es.map Prod.swap).map (tag (order es)) = withRank es := by rw [List.map_map];rfl
  rw [strict_row f h k,←a]
  conv_rhs => rw [List.filter_map]
  rfl

end BitTape.Rank
#print axioms BitTape.Rank.restored
