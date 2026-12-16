module

public import BitYFlagBind

@[expose] public section

/-! Count the delayed recursion emitted for packet word reads, visiting
only the reached tail and preserving short reads. -/
namespace BitYFlagWord
open BitXCode BitYCost BitYDelayed
open BitYPre (add_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open BitSparsePacketReadClock (word word_slots)
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 30000
noncomputable section

noncomputable def step := YPrograms.code.BitSparsePacketReadClock.word._f
noncomputable def worker (ρ : T) := T.pair step.right ρ
noncomputable def hold (n : ℕ) (ρ η : T) := delay smaller (num n) (worker ρ) η
noncomputable def prior : ℕ → T → T → T
  | 0,_,_=>.nil
  | n+1,ρ,η=>hold n ρ η
noncomputable def fetch (n : ℕ) (ρ η : T) :=
  T.pair step.right.right.right (push (prior n ρ η) step.right.right (push (num n) step.right ρ))

noncomputable def result (n : ℕ) (bits : List Bool) :=
  let out := word n bits
  T.pair (match out.1 with
    | none => .nil
    | some (x,z) => .pair (.pair (BitYCoin.digits n x) (.bits z)) .nil) (num out.2)

noncomputable def cost (n : ℕ) := (n+1)*(150*n.size+1500)
noncomputable def clock (n : ℕ) := n*(150*n.size+1500)+600

theorem recover (n : ℕ) (ρ η : T) :
    Call (hold n ρ η) .nil (fetch n ρ η) (15*n.size+100) := by
  let e := T.pair .nil (hold n ρ η)
  have it := idx 2 (worker ρ) (env:=e) rfl
  have x := idx 1 (num n) (env:=e) rfl
  have y : Within (prev smaller) e (prior n ρ η) (15*n.size+30) := by
    cases n with
    | zero =>
      rw [num_zero] at x
      exact (x.no Within.literal).mono (by omega)
    | succ n =>
      have a := BitYFlagLaunch.pred x
      rw [Nat.add_sub_cancel] at a
      have f : Within (.snd .outer) e (.pair (.lam (body smaller)) (.pair (worker ρ) η)) 4 :=
        Within.outer.right
      exact (x.positive (Nat.succ_pos n) (.app f a .lam)).mono (by omega)
  exact Call.body (Within.no .arg (.app (.app it x .lam) y .lam) |>.mono (by omega))

theorem caseHigh {n i j k : ℕ} {a b c x y z e ρ : T}
    (r : Within a ρ (num (n+1)) i) (s : Within b ρ x j) (t : Within c ρ (.pair y e) k)
    {l : ℕ} (next : Within y (push (num n) y e) z l) :
    Within (.app (.app (.app BitYChoices.natCases a) b) c) ρ z
      (i+j+k+l+15*(n+1).size+40) := by
  let u := push (.pair y e) BitYChoices.natCases.right.right.right
    (push x BitYChoices.natCases.right.right (push (num (n+1)) BitYChoices.natCases.right ρ))
  have p := idx 2 (num (n+1)) (env:=u) rfl
  have f := BitYFlagLaunch.pred p
  rw [Nat.add_sub_cancel] at f
  exact (Within.app (.app (.app .lam r .lam) s .lam) t
    (p.positive (Nat.succ_pos n) (.app .arg f next))).mono (by omega)

theorem recursive {n : ℕ} {ρ η : T} {bits : List Bool} {v : T}
    (ih : Call (fetch n ρ η) (.bits bits) v (clock n))
    {a b e : T} {i j : ℕ} (x : Within a e (hold n ρ η) i) (y : Within b e (.bits bits) j) :
    Within (.app (.app (.lam (.app .arg (.literal .nil))) a) b) e v
      (i+j+15*n.size+clock n+110) := by
  exact (ih.run (.app .lam x ((recover n ρ η).run .arg .literal)) y).mono (by omega)

theorem loop (n : ℕ) (ρ η : T) (bits : List Bool) :
    Call (fetch n ρ η) (.bits bits) (result n bits) (clock n) := by
  induction n generalizing bits with
  | zero =>
    have a := within_eval% step.right.right.right at (T.pair (.bits bits) (fetch 0 ρ η)) using []
    exact Call.body (a.mono (by unfold clock; omega))
  | succ n ih =>
    have h := Nat.size_le_size (show n≤n+1 from Nat.le_succ n)
    have hh := Nat.mul_le_mul_left n (show 150*n.size+1500≤150*(n+1).size+1500 by omega)
    cases bits with
    | nil =>
      have a := within_eval% step.right.right.right at (T.pair (.bits []) (fetch (n+1) ρ η))
        using [caseHigh (n:=n)]
      exact Call.body (a.mono (by unfold clock; rw [Nat.add_mul n 1,one_mul]; norm_num only [Nat.succ_eq_add_one] at *; omega))
    | cons b bits =>
      have oneLe : Nat.size 1=1 := rfl
      have w := Nat.size_le_size (word_slots n bits)
      have e := ih bits
      let U := T.pair (.bits (b::bits)) (fetch (n+1) ρ η)
      unfold result at e ⊢
      rw [word]
      dsimp only at e ⊢
      cases hq : (word n bits).1 with
      | none =>
        rw [hq] at e
        have v := within_eval% step.right.right.right at U using
          [caseHigh (n:=n),recursive e,BitYPre.add_apply]
        exact Call.body (v.mono (by unfold clock; rw [Nat.add_mul n 1,one_mul,oneLe]; omega))
      | some p =>
        obtain ⟨z,rest⟩ := p
        rw [hq] at e
        have v := within_eval% step.right.right.right at U using
          [caseHigh (n:=n),recursive e,BitYPre.add_apply]
        exact Call.body (v.mono (by unfold clock; rw [Nat.add_mul n 1,one_mul,oneLe]; omega))

theorem word_run {n : ℕ} {bits : List Bool} {x y ρ : T} {i j : ℕ}
    (hx : Within x ρ (num n) i) (hy : Within y ρ (.bits bits) j) :
    Within (.app (.app YPrograms.code.BitSparsePacketReadClock.word x) y) ρ
      (result n bits) (i+j+cost n) := by
  let p := YPrograms.code.BitSparsePacketReadClock.word
  let e := push (.bits bits) p.right.right (push (num n) p.right ρ)
  let η := T.pair (BitYDelayed.call smaller) (push (num n) (.lam (BitYDelayed.call smaller)) e)
  let z := T.pair (worker e) η
  have w := idx 1 (num n) (env:=z) rfl
  have a := (recover n e η).run (Within.app .lam w .lam) .literal
  have t := Within.app (Within.app Within.lam (idx 1 (num n) (env:=e) rfl) Within.lam)
    (Within.lam (p:=step.right)) a
  have u := (loop n e η bits).run t (idx 0 (.bits bits) (env:=e) rfl)
  exact (Within.app (.app .lam hx .lam) hy u).mono (by unfold clock cost; rw [Nat.add_mul n 1,one_mul]; omega)

end
end BitYFlagWord
set_option linter.hashCommand false in
#print axioms BitYFlagWord.word_run
