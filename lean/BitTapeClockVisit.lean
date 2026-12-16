module

public import BitTapeSegment
public import BitZClockExit

@[expose] public section

/-! A physical prefix for the deterministic clock tree. The changed exit
opcode cannot fire early, by the no-return property of the old control. -/
namespace BitTape.Clock
open BitXCode (T)
open BitXHeap (Valid)
open BitYBatch (labels oldPc pack program)
open BitZClock (budget)
open BitYParameters (params)
variable {p : T} {n N k : ℕ} {s t : BitXHeap.State 32 (labels p)}
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

def cutoff (p : T) := Arena.stopAt (program p) (oldPc p 36)

theorem reaches (h : BitXHeap.Tree.Steps (program p) n s t) (label : t.pc=oldPc p 36) :
    BitXHeap.Tree.Steps (cutoff p) n s t := by
  induction h with
  | refl => exact .refl _
  | @cons s t u n e h ih =>
    apply BitXHeap.Tree.Steps.cons _ (ih label)
    have ne := BitZClock.before (p:=p) h e label
    change BitXHeap.dispatch BitXHeap.logical s ((cutoff p).code s.pc)=_
    rw [show (cutoff p).code s.pc=(program p).code s.pc by simp [cutoff,Arena.stopAt,ne]]
    exact e

def segment (p : T) := Arena.segment (program p) (oldPc p 36)
def entryBank (p : T) (N k : ℕ) := Arena.initial (program p) N (BitYBatch.pack k 0)

theorem visit (h : BitXHeap.Tree.Steps (program p) n (BitXHeap.start (program p) N (BitYBatch.pack k 0)) t)
    (label : t.pc=oldPc p 36) :
    Valid t N ∧ t.top≤N.size+(BitYBatch.pack k 0).size+n ∧
    ∃ o : List Bool, o.length≤n ∧
      (segment p).Exec (entryBank p N k) (Arena.bank t o)
        (Arena.segmentCost N.size (BitYBatch.pack k 0).size n) := by
  obtain ⟨v,e⟩ := BitXHeap.start_valid (program p) N (BitYBatch.pack k 0)
  obtain ⟨a,b⟩ := Arena.valid_top h v
  rw [e] at b
  exact ⟨a,b,Arena.segment_exec (P:=program p) (reaches (p:=p) h label) label⟩

def Computes (p : T) (d : ℕ) : Prop :=
  ∀ N k : ℕ, 0 < N → ∃ t : BitXHeap.State 32 (labels p),
    Valid t N ∧ BitXHeap.Tree.Rep t.mem t.top (params N k) (t.ptr 4) ∧
    t.top≤N.size+(BitYBatch.pack k 0).size+budget p d N k ∧
    ∃ o : List Bool, o.length≤budget p d N k ∧
      (segment p).Exec (entryBank p N k) (Arena.bank t o)
        (Arena.segmentCost N.size (BitYBatch.pack k 0).size (budget p d N k))

theorem uniform : ∃ p d, Computes p d := by
  obtain ⟨p,d,h⟩ := BitZClock.steps
  refine ⟨p,d,?_⟩
  intro N k pos
  obtain ⟨t,⟨n,le,path⟩,label,rep⟩ := h N k pos
  obtain ⟨v,top,o,len,run⟩ := visit (p:=p) (N:=N) (k:=k) path label
  refine ⟨t,v,rep,top.trans (Nat.add_le_add_left le _),o,len.trans le,run.mono ?_⟩
  unfold Arena.segmentCost Arena.work Arena.tick Arena.price
  gcongr

end BitTape.Clock
#print axioms BitTape.Clock.uniform
