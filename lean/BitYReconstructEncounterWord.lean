module

public import BitYReconstructEncounterAtom
public import BitYSparseQueue
import all BitFlagScanVolume

@[expose] public section

/-! The record's multiplicity is shared by the atoms of its word.
Per-row bounds come from the volume of the actual record list. -/
noncomputable section
namespace BitYReconstructEncounter
open BitXCode BitYCost BitYPre
open BitYPublic (RRows RRecords RPair RWord)
open NativeMixedLedger (Archive FieldSlot slotID slotID_injective)
open BitYReconstructArchive
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open BitYPublic (RAtom)
open FifthSignedSourceWord (RationalKey correction)
open NativePhysicalExponents (entries)
open LiteralPublicRational (Entry code)
open BitYArithmetic (size_mul size_add)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
variable {raw k W K i j l n m : ℕ} {A : Archive raw k}
variable {x y z t f g u v ρ P Q : T}
variable {α : Type} {R : Rel α} {xs ys : List α}
open BitYReconstruct (listTree)
open BitYReconstruct (entryTree keyTree)
variable {d : ℕ} {a : Atom} {pe : ℕ×ℕ}
open private words from BitFlagScanVolume
abbrev Record := (ℕ×ℕ)×Word
variable {r : Record} {rs : Records}

def wordEntries (d : ℕ) (r : Record) := r.2.flatMap (block d r.1.2)

theorem word_len {w : Word} (h : ∀ a∈w,BitFlagRowData.Atoms a W W) :
    (w.flatMap (block d m)).length ≤ w.length*(W+2) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have step := ih fun b hb=>h b (List.mem_cons_of_mem _ hb)
    have alen := (h a List.mem_cons_self).2.1
    have len : (block d m a).length ≤ W+2 := by
      simp only [block,correction,List.length_map,List.length_cons]
      omega
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem entries_eq (d : ℕ) (rs : Records) : entries d rs = rs.flatMap (wordEntries d) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [entries,ih,List.flatMap_cons,wordEntries,List.flatMap_def]
    rfl

def wordBody := gather (atomBody.literal.mk (T.outer.mk T.arg.fst.snd)) T.arg.snd
def wordPrice (W : ℕ) := blockPrice (atomPrice W) (W+2) W+25

theorem word_run (hd : d.size ≤ W) (hw : r.1.2.size ≤ W)
    (len : r.2.length ≤ W) (ha : ∀ a∈r.2,BitFlagRowData.Atoms a W W)
    (h : RP RPair RWord r t) :
    Call (.pair wordBody (num d)) t (listTree entryTree (wordEntries d r)) (wordPrice W) := by
  obtain ⟨z,w,rfl,⟨p,e,rfl,_,he⟩,h⟩ := h
  change e=num r.1.2 at he
  subst e
  have arg := Within.arg (x:=T.pair (.pair p (num r.1.2)) w) (f:=.pair wordBody (num d))
  have ctx := Within.mk Within.outer arg.left.right
  have length (a) (mem : a∈r.2) : (block d r.1.2 a).length ≤ W+2 := by
    have h := (ha a mem).2.1
    simp only [block,correction,List.length_map,List.length_cons]
    omega
  have q := gather_run h length (fun a mem _ r=>atom_run hd hw (ha a mem) r)
    (Within.mk .literal ctx) arg.right
  have b := block_mono (K:=atomPrice W) (M:=W+2) len
  exact Call.body (q.mono (by unfold wordPrice; omega))

def recordsBody := gather (wordBody.literal.mk T.arg.fst) T.arg.snd
def recordsPrice (W : ℕ) := blockPrice (wordPrice W) (W*(W+2)) W+20

theorem records_run (hd : d.size ≤ W) (hv : BitYSparse.volume rs ≤ W)
    (h : RRecords rs t) (e : T) :
    Call (.pair recordsBody e) (.pair (num d) t)
      (listTree entryTree (entries d rs)) (recordsPrice W) := by
  rw [entries_eq]
  have shape := (words hv).1
  have length (r : Record) (mem : r∈rs) : (wordEntries d r).length ≤ W*(W+2) :=
    (word_len (shape r mem).2.2).trans (Nat.mul_le_mul_right _ (shape r mem).2.1)
  have arg := Within.arg (x:=T.pair (num d) t) (f:=.pair recordsBody e)
  have q := gather_run h length (fun r mem _ hr=>word_run hd
    (shape r mem).1 (shape r mem).2.1 (shape r mem).2.2 hr)
    (Within.mk .literal arg.left) arg.right
  have len := (BitFlagScan.length_le _ _).trans hv
  have b := block_mono (K:=wordPrice W) (M:=W*(W+2)) len
  exact Call.body (q.mono (by unfold recordsPrice; omega))

end BitYReconstructEncounter
#print axioms BitYReconstructEncounter.records_run
