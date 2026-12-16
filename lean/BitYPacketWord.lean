module

public import BitYSparseInterface
public import BitYReadWord
public import BitYUniform

@[expose] public section

/-! Prefix read and packed word construction. The front has exactly
the same tree representation as the re-encoded source word. -/
namespace BitYPacket
open BitXCode BitYCost BitYSparseCode
open BitSparsePacketReadClock (word word_value)
open KalaiExactCoin (Word encode)
open BitYCoin (digits)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

theorem enough (q : ℕ) (bits : List Bool) (h : q ≤ bits.length) :
    ∃ w t, word q bits = (some (w,t),q) ∧ q+t.length = bits.length := by
  induction q generalizing bits with
  | zero => exact ⟨(),bits,rfl,by simp⟩
  | succ q ih =>
    cases bits with
    | nil => simp at h
    | cons b xs =>
      obtain ⟨w,t,e,l⟩ := ih xs (by simpa using h)
      exact ⟨(b,w),t,by rw [word,e]; rfl,by rw [List.length_cons]; omega⟩

theorem short (q : ℕ) (bits : List Bool) (h : bits.length < q) :
    word q bits = (none,bits.length) := by
  induction q generalizing bits with
  | zero => omega
  | succ q ih =>
    cases bits with
    | nil => rfl
    | cons b xs =>
      rw [word,ih xs (by simpa using h)]
      rfl

theorem front (q : ℕ) (w : Word q) :
    digits q w = .bits (encode q w) ∧ (encode q w).length = q := by
  induction q with
  | zero => exact ⟨rfl,rfl⟩
  | succ q ih =>
    obtain ⟨b,t⟩ := w
    exact ⟨congrArg (T.pair (.bit b)) (ih t).1,congrArg Nat.succ (ih t).2⟩

def read (q bits : T) := T.app (.lam BitYCoin.loop) (.mk q bits)

variable {w i j : ℕ} {p q ρ : T} {bits : List Bool}

theorem prefixCost (n : Within p ρ (num w) i) (b : Within q ρ (.bits bits) j) :
    Within (read p q) ρ (BitYCoin.output w (word w bits).1) (i+j+BitYCoin.price w+3) := by
  rw [word_value]
  exact (Within.app .lam (n.mk b) (BitYCoin.read_loop w bits ρ)).mono (by omega)

def coord : T :=
  .branch (.fst .arg) (.branch (.fst (.snd .arg)) (.literal (num 0)) (.literal (num 1)))
    (.app .self (.mk (.app predCode (.fst .arg)) (.snd (.snd .arg))))

def steps (w : ℕ) := w*(15*w.size+40)+12

theorem coordinate (a : Word w) (k : Fin w) (ρ : T) :
    Within coord (push (.pair (num k.val) (digits w a)) coord ρ)
      (residue 2 (LiteralSparsePacket.readCode w a k)) (steps w) := by
  induction w with
  | zero => exact k.elim0
  | succ w ih =>
    obtain ⟨b,t⟩ := a
    refine Fin.cases ?_ (fun l => ?_) k
    · simp only [digits,Fin.val_zero,num_zero,LiteralSparsePacket.readCode,Fin.cases_zero]
      cases b
      · exact (Within.no Within.arg.left (Within.no Within.arg.right.left .literal)).mono
          (by unfold steps; omega)
      · exact (Within.no Within.arg.left (Within.yes Within.arg.right.left .literal)).mono
          (by unfold steps; omega)
    · simp only [digits,Fin.val_succ,LiteralSparsePacket.readCode,Fin.cases_succ]
      have t1 := Nat.size_le_size (show w ≤ w+1 by omega)
      have t2 := Nat.size_le_size (show l.val+1 ≤ w+1 by omega)
      have m := Nat.mul_le_mul_left w (show 15*w.size+40 ≤ 15*(w+1).size+40 by omega)
      have sub := BitYArithmetic.pred_counted (n:=l.val+1) (p:=3) (ρ:=push
        (.pair (num (l.val+1)) (.pair (.bit b) (digits w t))) coord ρ) (.fst (.fst .env))
      rw [Nat.add_sub_cancel] at sub
      exact (Within.positive Within.arg.left (Nat.succ_pos l.val)
        (Within.app .self (Within.mk sub Within.arg.right.right) (ih t l))).mono
        (by unfold steps; rw [Nat.add_mul w 1,one_mul]; omega)

def atIndex := T.app (.lam coord) (.mk .arg (.snd (BitXCode.index 1)))
def packBody := make (.fst .arg) atIndex
def packPrice (w : ℕ) := 3+w*(steps w+12)+w*(71*w.size+104)+37

theorem pack (w : ℕ) (a : Word w) (ρ : T) :
    ∃ z, Within packBody (push (.pair (num w) (digits w a)) packBody ρ) z (packPrice w) ∧
      RPacked w (BitSparsePackedInput.packed w a).value z := by
  rw [(BitSparsePackedInput.packed w a).agrees]
  let t := push (.pair (num w) (digits w a)) packBody ρ
  have len : Within (.fst .arg) t (num w) 3 := Within.arg.left
  apply make_eval (f:=LiteralSparsePacket.readCode w a) (c:=steps w+12) len
  intro k
  have src := idx 1 (.pair (num w) (digits w a)) (env:=push (num k.val) atIndex t) rfl
  exact ⟨_,(Within.app .lam (Within.arg.mk src.right)
    (coordinate a k (push (num k.val) atIndex t))).mono (by omega),rfl⟩

end BitYPacket
set_option linter.hashCommand false in
#print axioms BitYPacket.pack
