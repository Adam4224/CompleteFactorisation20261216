module

public import BitZClockRead

@[expose] public section

/-! The two binary words are copied to separate buffers before erasure. -/
namespace BitZClock
open BitXCode BitXHeap BitXHeap.Tree
local infixr:65 " ;; " => Traffic.seq
set_option maxHeartbeats 1600000

def readPair (w : ℕ) (m : RAM) (a : Word) : (Word × Word) × Traffic :=
  let c := load w m a
  let x := copy w m w (c.link false)
  let y := copy w m w (c.link true)
  ((x.1,y.1),check w ;; fetch w a ;; x.2 ;; y.2)

theorem readPair_eq {w t i x y : ℕ} {m : RAM} {h : Heap}
    (a : Rep h t (.pair (num x) (num y)) i) (ram : Represents w m t h)
    (room : t < 2^w) (fit : x.size+y.size ≤ w) :
    let r := readPair w m (encode w i)
    r.1 = (encode x.size x,encode y.size y) ∧ r.2.draws = 0 ∧
      r.2.price 32 w ≤ (w+3)*stepMax 32 w := by
  obtain ⟨dx,bx,cx⟩ := copy_eq (bs:=encode x.size x) a.left ram room (n:=w) (by simp; omega)
  obtain ⟨dy,by',cy⟩ := copy_eq (bs:=encode y.size y) a.right ram room (n:=w) (by simp; omega)
  rw [encode_length] at cx cy
  unfold readPair
  rw [ram i a.le]
  simp only [coded,dx,dy,Traffic.draws,check_draws,fetch,transfer_draws,bx,by',
    Nat.add_zero,true_and,Traffic.price]
  have hit := transfer_le 32 w false (encode w i) (encode_length _ _)
  have cost : (check w).price 32 w + (fetch w (encode w i)).price 32 w ≤ stepMax 32 w :=
    Nat.add_le_add (check_le _ _) (hit.trans (by omega))
  unfold fetch at cost
  have le : (x.size+1)*stepMax 32 w + (y.size+1)*stepMax 32 w + stepMax 32 w ≤
      (w+3)*stepMax 32 w := by
    rw [← Nat.add_mul,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

end BitZClock
