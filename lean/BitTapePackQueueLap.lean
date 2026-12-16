module

public import BitTapePackQueueBranches
public import BitTapePackQueueEnd

@[expose] public section

/-! One invocation plus the invariant for the reversed archive. A lap
releases its first label and either deposits one pivot or pays for the
early exit, including disposal of the unexamined labels. -/
namespace BitTape.Packing.Queue
open BitXCode (T num)
open TreeIO (tape width state)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open ReachedAuxiliaryPivot (Returned)
open BitTape.Compact (bin)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 56000
variable {N s : ℕ}

open PrivateFactorSearchLoop (consReturned)
variable {M K p n : ℕ} {ctx : T} {P : Draw.Block Pair.Port}
  {o : Answer N s} {a : List Bool}

def callback : Link Pair.Port Reg where
  toSlot
    | .x => some .arg
    | .second => some .flag
    | _ => none
  fromSlot
    | .arg => some .x
    | .flag => some .second
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro i j h;cases i <;> cases h <;> rfl

theorem sweep (h : Paid P ctx M K p o a) (l y : L) :
    (callback.drawSub P).Exec (invoke ctx l y (.pair ctx (num p)) true)
      (invoke ctx l y (replyTree p o) false) a K :=
  callback.drawRun h.2.2 (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i e;cases i <;> first | rfl | cases e)

def lap (P : Draw.Block Pair.Port) :=
  (Read.block.draw.seq (callback.drawSub P)).seq Commit.block.draw

def unit (M K : ℕ) := 8*M+K+18

theorem step (h : Paid P ctx M K p o a) (hc : width ctx ≤ M) (l y : L) :
    (lap P).Travel .src (place ctx (segment (num p)++l) y)
      (follow ctx l y p o) a (unit M K+disposal l y o) := by
  have r := (((Read.exec ctx (num p) l y).draw.seq (sweep h l y)).seq (commit ctx l y p o).draw)
  rw [List.nil_append,List.append_nil] at r
  have ne : place ctx (segment (num p)++l) y Reg.src ≠ [] := by
    change (segment (num p)++l)≠[]
    simp [segment]
  have b := h.1
  have d := h.2.1
  exact (r.travel ne).mono (by unfold unit; omega)

def Valid (M n : ℕ) (o : Returned N s) : Prop :=
  Finish.size o ≤ n*(M+1) ∧ ∀ ws, o=.row ws → ∀ r∈ws,width (pivotTree r) ≤ M

theorem retained (ctx : T) (y : L) (p : ℕ) (w : Fin s×Word) (r : Returned N s) :
    terminal ctx ((segment (pivotTree ((p,1),w))).reverse++y) r =
      terminal ctx y (consReturned (p,1) w r) := by
  cases r with
  | failed | factor => rfl
  | row ws =>
    simp only [terminal,consReturned,pivots,batch,List.flatMap_cons,List.reverse_append,List.append_assoc]

theorem longer {r : Returned N s} {w : Fin s×Word}
    (h : Valid M n r) (v : width (pivotTree ((p,1),w)) ≤ M) :
    Valid M (n+1) (consReturned (p,1) w r) := by
  cases r with
  | failed =>
    exact ⟨Nat.zero_le _,fun ws e=>by cases e⟩
  | factor =>
    exact ⟨h.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ n)),fun ws e=>by cases e⟩
  | row ws =>
    constructor
    · have c := h.1
      simp only [Finish.size,consReturned,pivots,batch,List.flatMap_cons,List.length_append,
        segment,TreeIO.tape_len,List.length_singleton,Nat.succ_mul] at c ⊢
      omega
    · intro us e j hj
      cases e
      rcases List.mem_cons.mp hj with rfl|a
      · exact v
      · exact h.2 ws rfl j a

theorem step_size {w : Fin s×Word} (h : Paid P ctx M K p (.row w : Answer N s) a) :
    width (pivotTree ((p,1),w)) ≤ M := by
  have d := h.2.1
  rw [replyTree,TreeIO.pair_width] at d
  omega

end BitTape.Packing.Queue
#print axioms BitTape.Packing.Queue.step
#print axioms BitTape.Packing.Queue.longer
