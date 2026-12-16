module

public import BitZClockRAM

@[expose] public section

/-! Copy a linked numeral into a sequential binary buffer of at most
w bits. Every digit follows an actual address and writes one bit. -/
namespace BitZClock
open BitXHeap BitXHeap.Tree BitXCode
local infixr:65 " ;; " => Traffic.seq
set_option maxHeartbeats 1600000

def copy (w : ℕ) (m : RAM) : ℕ → Word → Word × Traffic
  | 0,_ => ([],check w)
  | n+1,a =>
    if isZero a then ([],check w)
    else
      let c := load w m a
      let u := copy w m n (c.link true)
      ((!isZero (c.link false))::u.1,check w ;; fetch w a ;; u.2)

variable {m : RAM} {h : Heap} {w t i n : ℕ} {bs : Word}

theorem tag {b : Bool} (a : Rep h t (T.bit b) i) (room : t < 2^w) :
    (!isZero (encode w i)) = b := by
  have le := a.le
  cases b with
  | false =>
    have e := Rep.zero a
    rw [(zero_encode (le.trans_lt room)).mpr e]; rfl
  | true =>
    have e := Rep.pos a
    have ne := mt (zero_encode (le.trans_lt room)).mp e.ne'
    cases he : isZero (encode w i)
    · rfl
    · exact (ne he).elim

theorem copy_eq (a : Rep h t (T.bits bs) i) (ram : Represents w m t h) (room : t < 2^w)
    (bound : bs.length ≤ n) :
    let u := copy w m n (encode w i)
    u.1 = bs ∧ u.2.draws = 0 ∧ u.2.price 32 w ≤ (bs.length+1)*stepMax 32 w := by
  induction bs generalizing n i with
  | nil =>
    have e := Rep.zero a
    have eq : copy w m n (encode w i) = ([],check w) := by
      cases n <;> simp only [copy,(zero_encode (a.le.trans_lt room)).mpr e,ite_true]
    rw [eq]
    refine ⟨rfl,check_draws _,?_⟩
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul]
    exact (check_le _ _).trans (Nat.le_add_right _ _)
  | cons b bs ih =>
    change Rep h t (.pair (T.bit b) (T.bits bs)) i at a
    cases n with
    | zero => simp at bound
    | succ n =>
      obtain ⟨digits,draws,price⟩ := ih a.right (n:=n) (by simpa using bound)
      have ne := mt (zero_encode (a.le.trans_lt room)).mp a.pos.ne'
      rw [copy,ite_eq_right ne,ram i a.le]
      simp only [coded,tag a.left room,digits,Traffic.draws,draws,check_draws,
        fetch,transfer_draws,Nat.add_zero,true_and,Traffic.price,List.length_cons]
      have hit := transfer_le 32 w false (encode w i) (encode_length _ _)
      have cost : (check w).price 32 w + (fetch w (encode w i)).price 32 w ≤ stepMax 32 w :=
        Nat.add_le_add (check_le _ _) (hit.trans (by omega))
      unfold fetch at cost
      rw [Nat.succ_mul]
      omega

end BitZClock
