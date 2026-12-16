module

public import BitTapeArenaExecute
public import BitTapeDry

@[expose] public section

/-! Run until first arrival at a designated label, without consuming
any random symbols. The proof identifies the complete boundary store. -/
namespace BitTape.Arena
open BitXHeap (Program Valid)
variable {r l N j n : ℕ} {P : Program r l}
set_option maxHeartbeats 2300000

def stopAt (P : Program r l) (q : Fin l) : Program r l :=
  {P with code:=fun i => if i=q then .fail else P.code i}

def segment (P : Program r l) (q : Fin l) :=
  let D := stopAt P q
  ((init P).seq ((flow D).program P.entry).dry).seq (once .flag (fun _ => .pop))

theorem valid_top {s t : BitXHeap.State 32 l} {P : Program 32 l}
    (a : BitXHeap.Tree.Steps P n s t) (v : Valid s N) :
    Valid t N ∧ t.top≤s.top+n := by
  induction a with
  | refl => exact ⟨v,le_rfl⟩
  | cons e _ ih =>
    have h := v.step P
    rw [e] at h
    obtain ⟨ok,le⟩ := ih h.1
    have := h.2
    exact ⟨ok,by omega⟩

def segmentCost (x y n : ℕ) := Boot.price x y + work (x+y) n + 5

theorem segment_exec {P : Program 32 l} {t : BitXHeap.State 32 l} {q : Fin l}
    (a : BitXHeap.Tree.Steps (stopAt P q) n (BitXHeap.start P N j) t) (e : t.pc=q) :
    ∃ o : List Bool, o.length≤n ∧
      (segment P q).Exec (initial P N j) (bank t o) (segmentCost N.size j.size n) := by
  obtain ⟨v,top⟩ := BitXHeap.start_valid P N j
  obtain ⟨o,h,len,p⟩ := (of_steps a).realize v (o:=[]) rfl
  refine ⟨o,by simpa using len,?_⟩
  have last := go_halt (P:=stopAt P q) t o false (by simp [stopAt,e])
  have b := (p.trans last.path).exec
  rw [top] at b
  have c := once_exec (m:=stoppedBank t o false) (s:=bank t o) .flag (fun _ => .pop)
    rfl (by intro i ne; exact other _ ne _)
  apply (((init_exec P N j).seq b.dry).seq c).mono
  unfold segmentCost
  omega

end BitTape.Arena
#print axioms BitTape.Arena.segment_exec
