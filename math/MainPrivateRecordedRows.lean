module

public import MainPrivateEpochProbability
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Astra 6.2. Actual retained rows have immutable slot bindings and the
private quota is their exact count, including the last permissible draw. -/
noncomputable section
namespace MainPrivateRecordedRows
open Finset MainPrivateScreenReports MainPrivateScreenScan MainPrivateStoppedDriver
open KalaiAdaptiveTranscript KalaiCompositeRow KalaiCompositeHalving
open RamifiedTranslation
open MainPrivateStoppedDriver (keep)
open scoped Classical
set_option maxRecDepth 15500
set_option maxHeartbeats 2400000

private def scanRows {N a : ℕ} (used : Counts) : ScanResult N a → Prop
  | .discarded f | .launch f _ _ => f.rows=used.rows
  | .stopped _ => True

private theorem scan_rows {N a : ℕ} (caps : Caps) (t : NumericalReports N) (order : List (Fin 5))
    (used : Counts) (st : State a) : scanRows used (scan caps t order used st) := by
  induction order generalizing used st with
  | nil => simp only [scan]; split_ifs <;> first | rfl | trivial
  | cons j js ih =>
    simp only [scan]
    split
    · split
      · exact ih _ _
      · rfl
    · trivial

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] {Row : Type*}
private def slotRows (used : Counts) : SlotReply (u*v) Row → Prop
  | .discarded f => f.rows=used.rows
  | .retained f _ => f.rows=used.rows+1
  | .halted reason => reason≠.rows

private theorem slot_rows (caps : Caps) (t : PublicTapes u v Row) (h : List (NormRep u v))
    (used : Counts) (z : NormRep u v) : slotRows used (attempt caps t h used z) := by
  unfold attempt
  split
  · rename_i unit
    let state := initial z.norm (normPositive z unit)
    have hs := scan_rows caps (t.reports h z) printedOrder used state
    cases e : scan caps (t.reports h z) printedOrder used state with
    | discarded f => simpa only [e,scanRows,slotRows] using hs
    | stopped _ => simp [slotRows]
    | launch f s c =>
      have eq : f.rows=used.rows := by simpa only [e,scanRows] using hs
      cases g : t.descend h z s c <;> simp [g,slotRows,bumpRow,eq]
  · unfold checkNorm
    split <;> simp [slotRows]

private theorem body_count (caps : Caps) (t : PublicTapes u v Row) (n : ℕ)
    (h : List (NormRep u v)) (used : Counts) (data : Fin n→NormRep u v)
    (bound : used.rows≤caps.rows) :
    let L := run (body caps t n h used) data
    L.result=.rows → used.rows+L.retained.length=caps.rows := by
  induction n generalizing used h with
  | zero =>
    simp only [body]
    split
    · intro _
      simpa only [run,List.length_nil,Nat.add_zero] using le_antisymm bound (by assumption)
    · simp [run]
  | succ n ih =>
    simp only [body]
    split
    · intro _
      simpa only [run,List.length_nil,Nat.add_zero] using le_antisymm bound (by assumption)
    · rename_i openRows
      simp only [run]
      let z := data 0
      let rest := fun i : Fin n => data i.succ
      have step := slot_rows caps t h used z
      cases e : attempt caps t h used z with
      | discarded f =>
        have val : f.rows=used.rows := by simpa only [e,slotRows] using step
        have later := ih (z::h) f rest (val ▸ bound)
        simpa only [z,rest,keep,Option.toList,List.map_nil,List.nil_append,List.length_map,val] using later
      | retained f row =>
        have val : f.rows=used.rows+1 := by simpa only [e,slotRows] using step
        have fb : f.rows≤caps.rows := by omega
        have later := ih (z::h) f rest fb
        intro ended
        have eq := later ended
        simp only [keep,Option.toList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
          List.length_cons,List.length_map]
        change used.rows+((run (body caps t n (z::h) f) rest).retained.length+1)=caps.rows
        omega
      | halted reason =>
        have neq : reason≠.rows := by simpa only [e,slotRows] using step
        intro ended
        exact (neq ended).elim

theorem row_count {n : ℕ} (caps : Caps) (t : PublicTapes u v Row) (I : Classes u v)
    (ends : Fin n→Classes u v) (rows : (recorded n caps t I ends).result=.rows) :
    (recorded n caps t I ends).retainedIDs.card=caps.rows := by
  have nodup := (recorded_ids n caps t I ends).1
  change ((recorded n caps t I ends).retained.map Prod.fst).toFinset.card=_
  rw [List.toFinset_card_of_nodup nodup,List.length_map]
  unfold recorded start at rows ⊢
  by_cases unit : IsUnit ((canonical I).norm : A u v)
  · rw [if_pos unit] at rows ⊢
    simpa only [zeroCounts,Nat.zero_add] using
      body_count caps t n [] zeroCounts (canonical ∘ ends) (Nat.zero_le _) rows
  · simp [unit,check_canonical_nonunit I unit,run] at rows

private theorem slot_sound (caps : Caps) (t : PublicTapes u v Row) (h : List (NormRep u v))
    (used : Counts) (z : NormRep u v) (f : Counts) (r : Row)
    (ret : attempt caps t h used z=.retained f r) :
    ∃ s : State z.norm,∃ proof : launchable (u*v) s,t.descend h z s proof=.completed r := by
  unfold attempt at ret
  split at ret
  · rename_i unit
    cases e : scan caps (t.reports h z) printedOrder used (initial z.norm (normPositive z unit)) with
    | discarded _ => simp [e] at ret
    | stopped _ => simp [e] at ret
    | launch f' s pf =>
      cases g : t.descend h z s pf with
      | discarded => simp [e,g] at ret
      | factor _ => simp [e,g] at ret
      | completed w =>
        simp only [e,g,SlotReply.retained.injEq] at ret
        exact ⟨s,pf,ret.2 ▸ g⟩
  · contradiction

private theorem body_sound (caps : Caps) (t : PublicTapes u v Row) (P : NormRep u v→Row→Prop)
    (valid : ∀ h z s pf row,t.descend h z s pf=.completed row → P z row)
    (n : ℕ) (h : List (NormRep u v)) (used : Counts) (data : Fin n→NormRep u v) :
    ∀ i r,(i,r)∈(run (body caps t n h used) data).retained → P (data i) r := by
  induction n generalizing h used with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i r member
    simp only [body] at member
    split at member
    · simp [run] at member
    · simp only [run] at member
      let z := data 0
      let rest := fun k : Fin n=>data k.succ
      let tail (c : Counts) := run (body caps t n (z::h) c) rest
      have later (c : Counts) (m : (i,r)∈(tail c).retained.map shift) : P (data i) r := by
        obtain ⟨⟨k,x⟩,hk,eq⟩ := List.mem_map.mp m
        have a : k.succ=i := congrArg Prod.fst eq
        have b : x=r := congrArg Prod.snd eq
        exact a ▸ b ▸ ih (z::h) c rest k x hk
      cases e : attempt caps t h used z with
      | discarded f =>
        exact later f (by simpa only [z,e,keep,Option.toList,List.map_nil,List.nil_append] using member)
      | retained f row =>
        change (i,r)∈(keep (attempt caps t h used z)).toList.map _ ++ _ at member
        rw [e] at member
        simp only [keep,Option.toList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons] at member
        rcases member with head|tailMem
        · have a : i=0 := congrArg Prod.fst head
          have b : r=row := congrArg Prod.snd head
          obtain ⟨s,pf,hm⟩ := slot_sound caps t h used z f row e
          exact a ▸ b ▸ valid h z s pf row hm
        · apply later f
          simpa only [z,e] using tailMem
      | halted reason =>
        simp only [z,e,keep,Option.toList,List.map_nil,List.nil_append,run] at member
        nomatch member

theorem retained_sound {n : ℕ} (caps : Caps) (t : PublicTapes u v Row) (I : Classes u v)
    (ends : Fin n→Classes u v) (P : NormRep u v→Row→Prop)
    (valid : ∀ h z s pf row,t.descend h z s pf=.completed row → P z row) :
    ∀ i r,(i,r)∈(recorded n caps t I ends).retained → P (canonical (ends i)) r := by
  unfold recorded start
  split
  · exact body_sound caps t P valid n [] zeroCounts (canonical ∘ ends)
  · simp [run]

end MainPrivateRecordedRows
