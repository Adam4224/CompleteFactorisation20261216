module

public import BitTapeModInvRound

@[expose] public section

/-! Initialize the extended Euclidean words and publish the final
coefficient, retaining the caller's modulus and operand. -/
namespace BitTape.Mod.Inv
open BitTape.Pick.Scalar (num)

def init : Block Wide :=
  (Block.copy x small (by decide)).seq ((Block.copy n large (by decide)).seq (seed.seq test))

def initPrice (w : ℕ) : ℕ := 10*w+15

theorem init_exec {N w a : ℕ} [NeZero N] (big : 1<N) (fit : N<2^w) (ha : a<N) :
    init.Exec (bank {x:=num w a,n:=num w N}) (bank (frame (N:=N) w (num w a) a N 1 0)) (initPrice w) := by
  let m : Data := {x:=num w a,n:=num w N}
  let m₁ := {m with small:=m.x}
  let m₂ := {m₁ with large:=m.n}
  have c₁ : (Block.copy x small (by decide)).Exec (bank m) (bank m₁) (3*w+4) := by
    have h : (Block.copy x small (by decide)).Exec (bank m) (bank m₁) (3*m.x.length+4) :=
      Block.copy_exec x small (by decide) rfl rfl rfl
        (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
    simpa only [m,Update.num_length] using h
  have c₂ : (Block.copy n large (by decide)).Exec (bank m₁) (bank m₂) (3*w+4) := by
    have h : (Block.copy n large (by decide)).Exec (bank m₁) (bank m₂) (3*m.n.length+4) :=
      Block.copy_exec n large (by decide) rfl rfl rfl
        (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
    simpa only [m,Update.num_length] using h
  have wp : 0<w := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,pow_zero] at fit; omega
  have c₃ := seed_exec wp m₂ (show m₂.n=num w N from rfl) rfl rfl
  have c₄ := test_exec (ha.trans fit) {m₂ with coSmall:=num w 1,coLarge:=num w 0} rfl rfl
  have h := c₁.seq (c₂.seq (c₃.seq c₄))
  simp only [frame,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt big,ZMod.val_zero]
  exact h.mono (by unfold initPrice Seed.price Gcd.Mark.price; omega)

def finish : Block Wide :=
  (Block.clear small).seq ((Block.clear large).seq ((Block.clear coSmall).seq
    (Block.move coLarge out (by decide))))

def finishPrice (w : ℕ) : ℕ := 7*w+16

theorem finish_exec {N w : ℕ} (x : List Cell) (g : ℕ) (u v : ZMod N) :
    finish.Exec (bank (frame w x 0 g u v))
      (bank {x:=x,n:=num w N,out:=num w v.val}) (finishPrice w) := by
  let m := frame w x 0 g u v
  let m₁ := {m with small:=[]}
  let m₂ := {m₁ with large:=[]}
  let m₃ := {m₂ with coSmall:=[]}
  have c₁ : (Block.clear small).Exec (bank m) (bank m₁) (m.small.length+2) :=
    Block.clear_exec small rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have c₂ : (Block.clear large).Exec (bank m₁) (bank m₂) (m.large.length+2) :=
    Block.clear_exec large rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have c₃ : (Block.clear coSmall).Exec (bank m₂) (bank m₃) (m.coSmall.length+2) :=
    Block.clear_exec coSmall rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have c₄ : (Block.move coLarge out (by decide)).Exec (bank m₃)
      (bank {x:=x,n:=num w N,out:=num w v.val}) (4*m.coLarge.length+7) :=
    Block.move_exec coLarge out (by decide) rfl rfl rfl rfl
      (by rintro (i|i) h j <;> cases i <;> first | rfl | exact (h rfl).elim | exact (j rfl).elim)
  refine (c₁.seq (c₂.seq (c₃.seq c₄))).mono ?_
  simp only [finishPrice,m,frame,Update.num_length]
  omega

end BitTape.Mod.Inv
