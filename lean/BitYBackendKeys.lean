module

public import BitYBackendRecords
public import BitPublicBackendReserve
import all BitArchiveKeys
import all BitFlagScanVolume

@[expose] public section

/-! The signed correction uses only reached prime labels and the
resident field slot. Its exponent includes the record multiplicity. -/
namespace BitYBackend
open Filter
open PrivateWordProduct (Records)
open NativeMixedLedger (slotID FieldSlot)
open NativePhysicalExponents (entries)
open BitFlagRowData (rational_length rational_width)
open BitFlagLabelWidths (corr)
open BitPublicBackendClock (keyWidths)
open LiteralPublicRational (Entry code)
open BitYSparse (Small volume self_size)
open private words from BitFlagScanVolume
open private rational_bound from BitArchiveKeys
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

theorem code_width {rs : Records} {w j : ℕ} (tags : 3≤w) (slot : j.size≤w)
    (h : BitFlagRowData.Words rs w w) (x : Entry) (mem : x∈entries j rs) : (code x.1).size≤2*w := by
  apply rational_bound tags
  induction rs with
  | nil => cases mem
  | cons r tl ih =>
    rw [entries,List.mem_append] at mem
    rcases mem with hl|hr
    · obtain ⟨l,hm,hz⟩ := List.mem_flatten.mp hl
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact corr j w a slot (fun pe hp=>((h r List.mem_cons_self).2.2 a ha).2.2 pe hp |>.1) v hv
    · exact ih (fun y hy=>h y (List.mem_cons_of_mem _ hy)) hr

theorem key_limit (xs : List Entry) (w : ℕ) (pos : 1≤w)
    (h : ∀ x∈xs,(code x.1).size≤w) : keyWidths xs≤w := by
  unfold keyWidths
  generalize 1=u at pos ⊢
  induction xs generalizing u with
  | nil => exact pos
  | cons x xs ih =>
    exact ih (fun _ hx=>h _ (List.mem_cons_of_mem _ hx)) _ (max_le pos (h x List.mem_cons_self))

def ratWidth (k N : ℕ) := bound k N + N.size+3

theorem rat_small (k : ℕ) : Small (ratWidth k) :=
  ((bound_small k).add Small.size).add (Small.const 3)

namespace Call
variable {k N : ℕ}
noncomputable def signed (x : Call k N) := BitPublicBackendReserve.entries x.archive x.ids

theorem local_entries (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ x : Call k N,∀ i : x.archive.Row,
    let xs := entries (slotID (x.archive.origin i)) (x.archive.record i)
    let w := ratWidth k N
    xs.length≤w*(w*(w+2)) ∧ ∀ z∈xs,(code z.1).size≤2*w ∧ z.2.natAbs.size≤w+w := by
  filter_upwards [reached late] with N h
  intro x i xs w
  have v : volume (x.archive.record i)≤w := ((h x).2 i).1.trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have source := (words v).1
  have slot : (slotID (x.archive.origin i)).size≤w := by
    apply (self_size _).trans
    have g (j : FieldSlot N.size) : slotID j ≤ N.size := by
      cases j with
      | none => exact Nat.zero_le _
      | some i => exact i.isLt
    exact (g _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have tags : 3≤w := Nat.le_add_left _ _
  refine ⟨rational_length _ _ _ _ ((BitFlagScan.length_le _ _).trans v) source,?_⟩
  intro z hz
  exact ⟨code_width tags slot source z hz,rational_width _ _ _ _ (by omega) source z hz⟩

end Call
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Call.local_entries
