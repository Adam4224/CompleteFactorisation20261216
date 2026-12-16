module

public import BitTapeChrono
public import BitTapeChronoFinish

@[expose] public section

/-! Completeness for the chronological selector. A strict log never
contains two occurrences of one key. The positional tally treats
out-of-order or repeated requests as failed chronological selections,
even if the lookup has returned one value per request. -/
namespace BitTape.Chrono
open Tickets (plain template)
open Lookup (requests TableFit)
open SparseSequentialJoin (attach Ordered)
open PrivateChronologicalScalars (select)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {V : Type} {w b : ℕ} {ids : List ℕ} {xs : List (ℕ × V)}

theorem strict_on_hit {picked : List (ℕ × V)}
    (order : (xs.map Prod.fst).Pairwise (·<·)) (hit : select ids xs=some picked) :
    ids.Pairwise (·<·) := by
  induction xs generalizing ids picked with
  | nil =>
    cases ids with
    | nil => exact .nil
    | cons => cases hit
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp (show (j::xs.map Prod.fst).Pairwise (·<·) from order)
    cases ids with
    | nil => exact .nil
    | cons i ids =>
      by_cases eq : j=i
      · subst j
        rw [select,ite_eq_left rfl] at hit
        cases t : select ids xs with
        | none => simp [t] at hit
        | some r =>
          obtain ⟨keys,seen⟩ := PrivateChronologicalScalars.select_exact t
          refine List.pairwise_cons.mpr ⟨?_,ih tail t⟩
          intro b hb
          rw [←keys] at hb
          obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
          exact head _ (List.mem_map.mpr ⟨p,seen p hp,rfl⟩)
      · rw [select,ite_eq_right eq] at hit
        split at hit
        · exact ih tail hit
        · cases hit

theorem full_coverage (rows : List Row) {i : ℕ} (h : (attach (ids.zipIdx i) rows).length=ids.length) :
    ∀ j ∈ ids, ∃ v, (j,v) ∈ rows := by
  induction ids generalizing i with
  | nil => simp
  | cons j ids ih =>
    have le := Lookup.attach_length (ids.zipIdx (i+1)) rows
    rw [List.length_zipIdx] at le
    cases e : SparseSequentialJoin.lookup j rows with
    | none =>
      simp only [List.zipIdx_cons,attach,List.filterMap_cons,e,Option.map_none,List.length_cons] at h
      unfold attach at le
      omega
    | some v =>
      have t : (attach (ids.zipIdx (i+1)) rows).length = ids.length := by
        simpa [attach,e] using h
      intro a ha
      rcases List.mem_cons.mp ha with rfl|m
      · exact ⟨v,Lookup.lookup_mem e⟩
      · exact ih t a m

theorem length_le (ids : List ℕ) (rows : List Row) : (attach ids.zipIdx rows).length ≤ ids.length := by
  simpa only [List.length_zipIdx] using Lookup.attach_length ids.zipIdx rows

theorem count_ok (encode : V → List Bool) (order : (xs.map Prod.fst).Pairwise (·<·)) :
    (attach ids.zipIdx (Sparse.payloads encode xs)).length=Strict.required ids ↔
      ∃ picked, select ids xs=some picked := by
  constructor
  · intro h
    have le := length_le ids (Sparse.payloads encode xs)
    have bound := (Strict.bounds ids).1
    have eq : Strict.required ids=ids.length := by omega
    apply PrivateChronologicalScalars.select_total ((Strict.exact_count ids).mp eq) order
    rw [eq] at h
    intro j hj
    obtain ⟨v,hv⟩ := full_coverage _ h j hj
    obtain ⟨⟨i,x⟩,hx,e⟩ := List.mem_map.mp hv
    have same : i=j := congrArg Prod.fst e
    exact ⟨x,same ▸ hx⟩
  · rintro ⟨picked,hit⟩
    have eq := (Strict.exact_count ids).mpr (strict_on_hit order hit)
    have keys := (PrivateChronologicalScalars.select_exact hit).1
    rw [Lookup.chronological_result encode order hit,List.length_map,List.length_zipIdx,eq,
      ←keys,List.length_map]

theorem output_length {rows : List Row} (fit : TableFit w b rows) :
    (output w rows).length ≤ rows.length*(w+b+3) := by
  induction rows with
  | nil => simp [output,block]
  | cons v rows ih =>
    rw [show output w (v::rows) = ready w v++output w rows from rfl,
      List.length_append,ready,length_stage,List.length_cons,Nat.succ_mul]
    have h := (fit v List.mem_cons_self).2
    have g := ih (fun x hx=>fit x (List.mem_cons_of_mem _ hx))
    omega

end BitTape.Chrono
#print axioms BitTape.Chrono.count_ok
