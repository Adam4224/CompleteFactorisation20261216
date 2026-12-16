module

public import BitYBackendRecords

@[expose] public section

/-! Count expanded atoms and their actual coordinate widths using
record multiplicity bounds, including pivot records of weight one. -/
namespace BitYBackend
open Filter
open NativeMixedLedger (Archive)
open LateAuxiliarySchedule (base)
open BitFlagScan (atom record hit parts length_le)
open BitPublicReconstructionReserve (envelope atomBits)
open MainInternalRequestLoop (Atom)
open LiteralPhysicalFieldData (copies)
open BitYSparse (wordBits volume)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem Rate.pull {X Y : ℕ→Type} {a : ℝ} {f : Cost X} (h : Rate a f)
    (g : ∀ N,Y N→X N) : Rate a (fun N y=>f N (g N y)) := by
  refine ⟨h.sign,fun η pos=>?_⟩
  filter_upwards [h.bound η pos] with N hN
  exact fun y=>hN _

theorem flat_bound {α β : Type} (f : α→List β) (xs : List α) (n : ℕ)
    (h : ∀ x∈xs,(f x).length≤n) : (xs.flatMap f).length≤xs.length*n := by
  rw [List.flatMap_def,List.length_flatten,List.map_map]
  exact BitFlagLists.sum_bound xs h

theorem envelope_le (xs : List Atom) (u w : ℕ) (le : u≤w) (h : ∀ x∈xs,atomBits x≤w) :
    envelope u xs ≤ w := by
  induction xs generalizing u with
  | nil => exact le
  | cons x xs ih =>
    exact ih _ (max_le le (h x List.mem_cons_self)) (fun _ hx=>h _ (List.mem_cons_of_mem _ hx))

theorem point_le {x : Atom} {w : ℕ} (h : (atom x).bits≤w) : atomBits x≤w := by
  obtain ⟨a,b⟩ := parts (parts h).1
  exact max_le ((Nat.le_succ _).trans a) ((Nat.le_succ _).trans b)

namespace Focus
variable {k : ℕ} (late : 15≤k)
include late

theorem records : ∀ᶠ N : ℕ in atTop,∀ x : Focus k N,
    x.reports.length≤x.call.ids.length*bound k N ∧
    ∀ t∈x.reports,t.1.2≤N.size+1 ∧ wordBits t.2≤bound k N := by
  filter_upwards [Call.reached late] with N h
  intro x
  have all (i : x.call.archive.Row) := (h x.call).2 i
  constructor
  · unfold reports
    apply flat_bound
    intro i _
    unfold Archive.fieldRecord
    split
    · exact (length_le _ _).trans (all i).1
    · exact Nat.zero_le _
  · intro t ht
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp ht
    unfold Archive.fieldRecord at mem
    split at mem
    · exact ⟨(all i).2 t mem,(parts (hit (all i).1 mem)).2⟩
    · contradiction

theorem copies_bound : ∀ᶠ N : ℕ in atTop,∀ x : Focus k N,
    x.atoms.length≤x.reports.length*(bound k N*(N.size+1)) ∧
    x.span≤x.leading+bound k N := by
  filter_upwards [records late] with N h
  intro x
  have all := (h x).2
  constructor
  · unfold atoms copies
    rw [List.length_flatten,List.map_map]
    apply BitFlagLists.sum_bound
    intro t ht
    dsimp only [Function.comp_apply]
    rw [List.length_flatten,List.map_map]
    refine (BitFlagLists.sum_bound t.2 (v:=N.size+1) ?_).trans
      (Nat.mul_le_mul_right _ ((length_le atom t.2).trans (all t ht).2))
    intro a _
    simpa only [Function.comp_apply,List.length_replicate] using (all t ht).1
  · apply envelope_le _ _ _ (Nat.le_add_right _ _)
    intro a ha
    obtain ⟨ys,hys,inY⟩ := List.mem_flatten.mp ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hys
    obtain ⟨zs,hzs,inZ⟩ := List.mem_flatten.mp inY
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hzs
    have eq := (List.mem_replicate.mp inZ).2
    subst a
    exact (point_le (hit (all t ht).2 hb)).trans (Nat.le_add_left _ _)

theorem reports_rate : Rate (base k) (fun N (x : Focus k N)=>x.reports.length) :=
  by
    have ids : Rate (base k) (fun N (x : Focus k N)=>x.call.ids.length) :=
      (Call.ids_rate late).pull (fun N (x : Focus k N)=>x.call)
    refine (ids.right (Rate.small (bound_small k))).mono ?_
    filter_upwards [records late] with N h
    exact fun x=>(h x).1

theorem atoms_rate : Rate (base k) (fun N (x : Focus k N)=>x.atoms.length) :=
  ((reports_rate late).right ((Rate.small (bound_small k)).left (Rate.bits.add (Rate.c 1)))).mono
    ((copies_bound late).mono fun _ h x=>(h x).1)

theorem span_rate : Rate 0 (fun N (x : Focus k N)=>x.span) :=
  ((leading_rate late).add (Rate.small (bound_small k))).mono
    ((copies_bound late).mono fun _ h x=>(h x).2)

end Focus
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Focus.atoms_rate
set_option linter.hashCommand false in
#print axioms BitYBackend.Focus.span_rate
