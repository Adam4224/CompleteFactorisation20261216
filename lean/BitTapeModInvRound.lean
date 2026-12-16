module

public import BitTapeModInvData

@[expose] public section

/-! Replace both Euclidean words and their coefficients by sequential
moves. All division, product and guard tapes are consumed. -/
namespace BitTape.Mod.Inv
open BitTape.Pick.Scalar (num)

def shuffle : Block Wide :=
  (Block.clear large).seq ((Block.clear coLarge).seq
    ((Block.move small large (by decide)).seq ((Block.move coSmall coLarge (by decide)).seq
    ((Block.move r small (by decide)).seq ((Block.move nextSlot coSmall (by decide)).seq
    ((Block.clear q).seq ((Block.clear product).seq (Block.clear flag))))))))

def shifted (m : Data) : Data :=
  {m with small:=m.r,large:=m.small,coSmall:=m.next,coLarge:=m.coSmall,r:=[],q:=[],product:=[],next:=[],flag:=[]}

def shufflePrice (w : ℕ) : ℕ := 20*w+47

theorem shuffle_exec (m : Data) (w : ℕ) (a : m.small.length=w) (b : m.large.length=w)
    (u : m.coSmall.length=w) (v : m.coLarge.length=w)
    (s : m.r.length=w) (t : m.next.length=w) (qLen : m.q.length=w)
    (p : m.product.length=w) (live : m.flag=[.mark]) :
    shuffle.Exec (bank m) (bank (shifted m)) (shufflePrice w) := by
  let m₁ := {m with large:=[]}
  let m₂ := {m₁ with coLarge:=[]}
  let m₃ := {m₂ with small:=[],large:=m.small}
  let m₄ := {m₃ with coSmall:=[],coLarge:=m.coSmall}
  let m₅ := {m₄ with r:=[],small:=m.r}
  let m₆ := {m₅ with next:=[],coSmall:=m.next}
  let m₇ := {m₆ with q:=[]}
  let m₈ := {m₇ with product:=[]}
  have s₁ : (Block.clear large).Exec (bank m) (bank m₁) (m.large.length+2) :=
    Block.clear_exec large rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have s₂ : (Block.clear coLarge).Exec (bank m₁) (bank m₂) (m.coLarge.length+2) :=
    Block.clear_exec coLarge rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have s₃ : (Block.move small large (by decide)).Exec (bank m₂) (bank m₃) (4*m.small.length+7) :=
    Block.move_exec small large (by decide) rfl rfl rfl rfl
      (by rintro (i|i) h j <;> cases i <;> first | rfl | exact (h rfl).elim | exact (j rfl).elim)
  have s₄ : (Block.move coSmall coLarge (by decide)).Exec (bank m₃) (bank m₄) (4*m.coSmall.length+7) :=
    Block.move_exec coSmall coLarge (by decide) rfl rfl rfl rfl
      (by rintro (i|i) h j <;> cases i <;> first | rfl | exact (h rfl).elim | exact (j rfl).elim)
  have s₅ : (Block.move r small (by decide)).Exec (bank m₄) (bank m₅) (4*m.r.length+7) :=
    Block.move_exec r small (by decide) rfl rfl rfl rfl
      (by rintro (i|i) h j <;> cases i <;> first | rfl | exact (h rfl).elim | exact (j rfl).elim)
  have s₆ : (Block.move nextSlot coSmall (by decide)).Exec (bank m₅) (bank m₆) (4*m.next.length+7) :=
    Block.move_exec nextSlot coSmall (by decide) rfl rfl rfl rfl
      (by rintro (i|i) h j <;> cases i <;> first | rfl | exact (h rfl).elim | exact (j rfl).elim)
  have s₇ : (Block.clear q).Exec (bank m₆) (bank m₇) (m.q.length+2) :=
    Block.clear_exec q rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have s₈ : (Block.clear product).Exec (bank m₇) (bank m₈) (m.product.length+2) :=
    Block.clear_exec product rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have s₉ : (Block.clear flag).Exec (bank m₈) (bank (shifted m)) (1+2) :=
    Block.clear_exec (a:=[.mark]) flag live rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  refine (s₁.seq (s₂.seq (s₃.seq (s₄.seq (s₅.seq (s₆.seq (s₇.seq (s₈.seq s₉)))))))).mono ?_
  rw [a,b,u,v,s,t,qLen,p]
  unfold shufflePrice
  omega

def round : Block Wide := divide.seq (times.seq (subtract.seq (shuffle.seq test)))

def roundPrice (w : ℕ) : ℕ :=
  Rem.price w w+Mul.price w w w+Sub.price w+shufflePrice w+Gcd.Mark.price w+4

theorem round_exec {N w a b : ℕ} [NeZero N] (fit : N<2^w) (pos : 0<a)
    (ha : a<2^w) (hb : b<2^w) (x : List Cell) (u v : ZMod N) :
    round.Exec (bank (frame w x a b u v)) (bank (frame w x (b%a) a (next a b u v) u)) (roundPrice w) := by
  let m := frame w x a b u v
  let m₁ := {m with r:=num w (b%a),q:=num w (b/a)}
  let p := ((b/a:ℕ):ZMod N)*u
  let m₂ := {m₁ with product:=num w p.val}
  let m₃ := {m₂ with next:=num w (next a b u v).val}
  have h := divide_exec pos ha hb m rfl rfl rfl rfl
  have g := times_exec (NeZero.pos N) fit ((Nat.div_le_self b a).trans_lt hb)
    ((ZMod.val_lt u).trans fit) m₁ rfl rfl rfl rfl
  rw [product_residue (b/a) u] at g
  change times.Exec _ (bank m₂) _ at g
  have s := subtract_exec fit v p m₂ rfl rfl rfl rfl
  change subtract.Exec _ (bank m₃) _ at s
  have moves := shuffle_exec m₃ w (Update.num_length ..) (Update.num_length ..) (Update.num_length ..)
    (Update.num_length ..) (Update.num_length ..) (Update.num_length ..) (Update.num_length ..)
    (Update.num_length ..) (by simp [m₃,m₂,m₁,m,frame,Gcd.Mark.flag,pos.ne'])
  have t := test_exec ((Nat.mod_lt b pos).trans ha) (shifted m₃) rfl rfl
  exact (h.seq (g.seq (s.seq (moves.seq t)))).mono (by unfold roundPrice; omega)

end BitTape.Mod.Inv
