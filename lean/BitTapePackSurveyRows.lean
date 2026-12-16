module

public import BitTapePackSurveyRun

@[expose] public section

/-! Both sources reload the resident field family from the short
packet for each individual record. This avoids serializing the closure. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 340000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
open BitTape.Private
open NativeMixedLedger (Family FieldSlot)
open PrivateWordProduct (Records)
open BitFlagScan (scan peak_spec row)
open BitFlagEmitterProfile (outputCount)
open BitSparseResidentLayout (archiveFlags)
open SparseParityRuns (flags)
open RetainedColumnCodes (code)
open LiteralPublicFlags (emit)
open BitYFlag (Ready privateBody pivotBody rowCost)
open Probe.Cache (flagCode flagTime flagPrice)
variable {k N n B K : ℕ} {F : Family N k}
noncomputable section
namespace Survey

open BitYBackend (Final)
open BitYBackend.Call (rows)
variable {z : Final k N} {ctx : T} {M : ℕ}


def program (body : T) : T := .pair
  (.app (.lam body) (.mk (.app (.literal flagCode) (.fst .arg)) (.snd .arg))) .nil

def unit (k N B : ℕ) := flagTime k N + rowCost (flagPrice k N) B + 70

theorem apply_program {body x f y : T} (request : Call flagCode ctx f (flagTime k N))
    (run : ∀ c, Within body (.pair (.pair f x) c) y (rowCost (flagPrice k N) B+50)) :
    Call (program body) (.pair ctx x) y (unit k N B) := by
  have arg : Within .arg (.pair (.pair ctx x) (program body)) (.pair ctx x) 2 := .arg
  exact Call.body ((Within.app .lam ((request.run .literal arg.left).mk arg.right) (run _)).mono
    (by unfold unit;omega))

def room (z : Final k N) :=
  (scan z.call.F z.call.archive.privateRows z.call.archive.pivotRows).1
def main (z : Final k N) := z.call.archive.privateRows.map (fun r=>keys z.call.F none r.2 true)
def aux (z : Final k N) := z.call.archive.pivotRows.map
  (fun r=>keys z.call.F (some r.2.1) [(r.1,r.2.2)] false)
def table (z : Final k N) := main z ++ aux z
def m₀ (z : Final k N) := z.call.archive.privateRows.length
def target (z : Final k N) := largest (table z)
def scale (M : ℕ) (z : Final k N) :=
  M + z.call.rows.size + limit (room z) + unit k N (room z)

theorem table_len (z : Final k N) : (table z).length=z.call.rows := by
  simp [table,main,aux,rows]

theorem tags (z : Final k N) : 3≤ room z := by
  unfold room scan
  exact (peak_spec _ _).1.trans (le_max_left _ _)

theorem rooms_aux (F : Family N k) (rs : NativePhysicalPrepared.Returned n)
    (ps : NativeObservedArchive.PivotRows k) :
    (∀ r∈rs,(row F none r.2).bits≤(scan F rs ps).1) ∧
    (∀ r∈ps,(row F (some r.2.1) [(r.1,r.2.2)]).bits≤(scan F rs ps).1) := by
  have v : (scan F rs ps).1 ≤ (scan F rs ps).1 := le_rfl
  unfold scan at v
  dsimp only at v
  obtain ⟨l,rh⟩ := max_le_iff.mp v
  constructor
  · intro r hr
    exact ((peak_spec _ rs).2 r hr).trans l
  · intro r hr
    exact ((peak_spec _ ps).2 r hr).trans rh

theorem rooms (z : Final k N) :
    (∀ r∈z.call.archive.privateRows,(row z.call.F none r.2).bits ≤ room z) ∧
    (∀ r∈z.call.archive.pivotRows,(row z.call.F (some r.2.1) [(r.1,r.2.2)]).bits ≤ room z) := rooms_aux z.call.F z.call.archive.privateRows z.call.archive.pivotRows

theorem widths (z : Final k N) :
    largest (main z) ≤ limit (room z) ∧ largest (aux z) ≤ limit (room z) := by
  constructor
  · apply largest_le.mpr
    intro xs hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact bound _ (tags z) ((rooms z).1 r hr)
  · apply largest_le.mpr
    intro xs hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact bound _ (tags z) ((rooms z).2 r hr)

theorem target_le (z : Final k N) : target z ≤ limit (room z) := by
  rw [target,table,largest_append]
  exact max_le (widths z).1 (widths z).2

theorem priv : Emits (Job.x (p:=program privateBody)) Job.h Job.size Job.out Job.z := (solver (program privateBody))
theorem piv : Emits (Job.x (p:=program pivotBody)) Job.h Job.size Job.out Job.z := (solver (program pivotBody))

theorem priv_rows (v : Valid z ctx M) :
    Rounds priv.code (priv.fee (cap (scale M z)))
      (retained z.call.archive.privateRows) (state ctx 0 0) (records (main z) 0)
      (state ctx (m₀ z) (largest (main z))) (m₀ z) := by
  have hr : (0+m₀ z).size≤ scale M z := by
    have e : m₀ z ≤ z.call.rows := Nat.le_add_right _ _
    rw [zero_add]
    exact (Nat.size_le_size e).trans (by unfold scale;omega)
  have sh : width ctx≤ scale M z := v.short.trans (by unfold scale;omega)
  have h := run (p:=program privateBody) privateTree
    (fun r=>keys z.call.F none r.2 true) z.call.archive.privateRows sh hr (Nat.zero_le _)
  rw [zero_add,Nat.zero_max] at h
  apply h
  intro r mem
  have cap := (largest_le.mp (widths z).1) _ (List.mem_map_of_mem (a:=r) mem)
  obtain ⟨f,a,b⟩ := v.family
  refine ⟨(v.kept r mem).trans (by unfold scale;omega),cap.trans (by unfold scale;omega),
    unit k N (room z),Nat.le_add_left _ _,apply_program a ?_⟩
  rw [←repr]
  exact BitYFlag.private_run b r ⟨_,_,rfl,rfl,Log.records_repr r.2⟩
    ((rooms z).1 r mem)

theorem piv_rows (v : Valid z ctx M) :
    Rounds piv.code (piv.fee (cap (scale M z)))
      (pivots z.call.archive.pivotRows) (state ctx (m₀ z) (largest (main z)))
      (records (aux z) (m₀ z)) (state ctx z.call.rows (target z)) z.call.archive.pivotRows.length := by
  have hr : (m₀ z+z.call.archive.pivotRows.length).size≤ scale M z := by
    change z.call.rows.size≤_
    unfold scale;omega
  have sh : width ctx≤ scale M z := v.short.trans (by unfold scale;omega)
  have sd := (widths z).1.trans (show limit (room z)≤ scale M z by unfold scale;omega)
  rw [target,table,largest_append]
  apply run (i:=m₀ z) (d:=largest (main z)) (p:=program pivotBody) pivotTree (fun r=>keys z.call.F (some r.2.1) [(r.1,r.2.2)] false)
    z.call.archive.pivotRows sh hr sd
  intro r mem
  have cap := (largest_le.mp (widths z).2) _ (List.mem_map_of_mem (a:=r) mem)
  obtain ⟨f,a,b⟩ := v.family
  refine ⟨(v.pivots r mem).trans (by unfold scale;omega),cap.trans (by unfold scale;omega),
    unit k N (room z),Nat.le_add_left _ _,apply_program a ?_⟩
  rw [←repr]
  exact BitYFlag.pivot_run b r ⟨_,_,rfl,Log.point_repr _,_,_,rfl,rfl,Log.word_repr _⟩
    ((rooms z).2 r mem)

end Survey
end
end BitTape.Packing
#print axioms BitTape.Packing.Survey.priv_rows
#print axioms BitTape.Packing.Survey.piv_rows
