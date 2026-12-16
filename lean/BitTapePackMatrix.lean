module

public import BitTapePackPairs
public import BitTapePickPattern

@[expose] public section

/-! Dense ranks match every binary search of the installed chart.
This is an ordered edge-list equality, including the row number
gaps caused by cancellations. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open LatePublicSparseErasure (keys supports)
open SparseOrderedColumns (ordered lookup sorted_ordered mem_ordered ordered_strict lookup_exact)
open SparseSequentialProducts (edges rowEdges)
open Emit (pairs)
noncomputable section
namespace Matrix

variable {A : Type} {code : A→ℕ} {m : ℕ}
def incidences (code : A→ℕ) (rs : List (List A)) := pairs (rs.map (List.map code)) 0

theorem index (inj : Function.Injective code) (rs : List (List A)) :
    Rank.order (incidences code rs)=(keys code rs).map code := by
  rw [Rank.order,incidences,Emit.pairs_snd,←List.map_flatten,keys]
  have a : (ordered id (rs.flatten.map code)).Pairwise (·<·) := sorted_ordered _ _
  have b : ((ordered code rs.flatten).map code).Pairwise (·<·) :=
    List.Pairwise.map _ (fun _ _ e=>e) (sorted_ordered code rs.flatten)
  refine List.Perm.eq_of_pairwise ?_ a b ?_
  · intro i j _ _ h g
    exact False.elim (Nat.lt_asymm h g)
  apply (List.perm_ext_iff_of_nodup (a.imp Nat.ne_of_lt) (b.imp Nat.ne_of_lt)).mpr
  intro c
  simp only [mem_ordered id Function.injective_id,List.mem_map,mem_ordered code inj]

def stream (code : A→ℕ) (rs : List (List A)) (i : Fin (keys code rs).length) :=
  code ((keys code rs).get i)

theorem hit (inj : Function.Injective code) (rs : List (List A)) {x : A} (hx : x∈rs.flatten) :
    ∃ j, lookup (stream code rs) (code x) = some j ∧
      j.val=((keys code rs).map code).idxOf (code x) := by
  have mem : x∈keys code rs := (mem_ordered code inj rs.flatten x).mpr hx
  let cs := (keys code rs).map code
  have lt : cs.idxOf (code x) < cs.length :=
    List.idxOf_lt_length_iff.mpr (List.mem_map_of_mem mem)
  let i : Fin (keys code rs).length := ⟨cs.idxOf (code x),lt.trans_eq (List.length_map _)⟩
  have got : stream code rs i=code x := by
    have eq := List.getElem_idxOf lt
    unfold cs at eq
    rw [List.getElem_map] at eq
    exact eq
  exact ⟨i,(congrArg (lookup (stream code rs)) got.symm).trans
    (lookup_exact _ (ordered_strict code rs.flatten) i),rfl⟩

theorem line (inj : Function.Injective code) (rs : List (List A)) (i : Fin rs.length) :
    rowEdges i (supports code rs rs.length i) =
      (rs.get i).map (fun x=>(((keys code rs).map code).idxOf (code x),i.val)) := by
  have eq : supports code rs rs.length i =
      (rs.get i).filterMap (fun x=>lookup (stream code rs) (code x)) := by
    simp only [supports,List.getElem?_toArray,List.getElem?_eq_getElem i.isLt,Option.getD_some,
      List.getElem_toArray,List.getElem_map,List.get_eq_getElem]
    rfl
  rw [eq,rowEdges]
  have sub : ∀ x∈rs.get i,x∈rs.flatten :=
    fun x hx=>List.mem_flatten.mpr ⟨_,List.get_mem _ _,hx⟩
  generalize rs.get i=xs at sub ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,hj,e⟩ := hit inj rs (sub x List.mem_cons_self)
    rw [List.filterMap_cons,hj,List.map_cons]
    simp only [List.map_cons,e,ih (fun y hy=>sub y (List.mem_cons_of_mem _ hy))]

theorem indexed (rs : List (List A)) :
    (rs.map (List.map code)).zipIdx =
      (List.finRange rs.length).map fun i=>((rs.get i).map code,i.val) := by
  apply List.ext_getElem
  · simp
  intro i h g
  simp only [List.getElem_zipIdx,List.getElem_map,List.getElem_finRange,List.get_eq_getElem,zero_add]
  rfl

theorem agree (inj : Function.Injective code) (rs : List (List A)) (len : rs.length=m) :
    (Rank.withRank (incidences code rs)).map Prod.swap = edges (supports code rs m) := by
  subst m
  rw [Rank.withRank,index inj,incidences,pairs,indexed,List.flatMap_map,edges]
  simp only [List.map_flatMap,List.map_map,Function.comp_def,Prod.swap_prod_mk]
  apply congrArg (fun f=>(List.finRange rs.length).flatMap f)
  funext i
  exact (line inj rs i).symm

end Matrix
end
end BitTape.Packing
#print axioms BitTape.Packing.Matrix.agree
