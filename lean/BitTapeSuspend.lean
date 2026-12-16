module

public import BitTapePrivateForestRound

@[expose] public section

/-! A local request may suspend for one random subroutine. The saved
input is paired with its reply and reclaimed before returning. -/
noncomputable section
namespace BitTape.Suspend
open BitXCode (T num)
open BitYCost (Within Call)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open TreeIO (tape width state)
open BitTape.Private.Forest (flag routed scratch runNode runNode_yes runNode_no)
open BitTape.Private
open BitYFeasible (Small)
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000
variable {p q : T}
def prepare (p : T) :=
  (Block.copy Port.x .first (by decide)).seq
    ((Order.Control.one flag).seq (scratch.subcall (TreeIO.body p)))

def complete (q : T) :=
  (Move.turn Port.first .arg (by decide)).seq ((Block.clear Port.second).seq
    ((Query.block q).seq ((Block.clear Port.x).seq (Block.move Port.first .x (by decide)))))

def step (p q : T) (P : Draw.Block Port) := (prepare p).draw.seq ((runNode P).seq (complete q).draw)

def prepFee (p : T) (old req : T) (act : Bool) (n : ℕ) :=
  3*width old+7+TreeIO.bill p old req act n

theorem prepare_exec {act : Bool} {old req : T} {n : ℕ}
    (h : Call p old (.pair req (.bit act)) n) :
    (prepare p).Exec (state old true) (routed old req act) (prepFee p old req act n) := by
  let s := setup (tape old) [] (tape old) (bin 1)
  let u := setup (tape old) (bin 1) (tape old) (bin 1)
  have c : (Block.copy Port.x .first (by decide)).Exec (state old true) s (3*(tape old).length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl
      (by intro i e; cases i <;> first | rfl | exact (e rfl).elim)
  have f : (Order.Control.one flag).Exec s u 1 :=
    Order.Control.exec _ _ _ (by intro i; cases i <;> rfl)
  have run : (scratch.subcall (TreeIO.body p)).Exec u (routed old req act)
      (TreeIO.bill p old req act n) := by
    apply scratch.subrun (TreeIO.one h)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i e; cases i <;> first | rfl | cases e
  refine (c.seq (f.seq run)).mono ?_
  simp only [prepFee,TreeIO.tape_len]
  omega

def commitPrice (q old reply new : T) (act : Bool) (n : ℕ) :=
  width reply+width old+4*width new+20+Query.fee q old reply new act n

theorem complete_exec {old reply new : T} {act : Bool} {n : ℕ}
    (proof : Call q (.pair reply old) (.pair new (.bit act)) n) :
    (complete q).Exec (routed old reply false) (state new act) (commitPrice q old reply new act n) := by
  let s := setup (tape old) (tape reply).reverse [] (bin 1)
  let u := setup [] [] (tape new) (bin act.toNat)
  have a : (Move.turn Port.first .arg (by decide)).Exec (routed old reply false) s ((tape reply).length+1) :=
    Move.turn_exec _ _ (by decide) (z:=[]) rfl rfl rfl (by simp only [List.append_nil]; rfl) (by
      intro i e f; cases i <;> first | rfl | exact (e rfl).elim | exact (f rfl).elim)
  have b : (Block.clear Port.second).Exec s (Query.input old reply) 3 :=
    Block.clear_exec _ (a:=bin 1) rfl rfl (by intro i e; cases i <;> first | rfl | exact (e rfl).elim)
  have c := Query.exec proof
  have d : (Block.clear Port.x).Exec (Query.output old new act) u ((tape old).length+2) :=
    Block.clear_exec _ rfl rfl (by intro i e; cases i <;> first | rfl | exact (e rfl).elim)
  have t : (Block.move Port.first .x (by decide)).Exec u (state new act) (4*(tape new).length+7) :=
    Block.move_exec _ _ (by decide) rfl rfl rfl rfl (by
      intro i e f; cases i <;> first | rfl | exact (e rfl).elim | exact (f rfl).elim)
  refine (a.seq (b.seq (c.seq (d.seq t)))).mono ?_
  simp only [TreeIO.tape_len,commitPrice]
  omega

def roundFee (p q : T) (old req reply new : T) (ask active : Bool) (u v n : ℕ) :=
  prepFee p old req ask u+commitPrice q old reply new active v+n+6

theorem go {P : Draw.Block Port} {active : Bool} {old req reply new : T} {coins : List Bool} {u v n : ℕ}
    (openQ : Call p old (.pair req (.bit true)) u)
    (draw : P.Exec (state req true) (state reply false) coins n)
    (closeQ : Call q (.pair reply old) (.pair new (.bit active)) v) :
    (step p q P).Exec (state old true) (state new active) coins (roundFee p q old req reply new true active u v n) := by
  have h := (prepare_exec openQ).draw.seq ((runNode_yes (old:=old) draw).seq (complete_exec closeQ).draw)
  rw [List.append_nil,List.nil_append] at h
  exact h.mono (by unfold roundFee; omega)

theorem idle (P : Draw.Block Port) {active : Bool} {old req new : T} {u v : ℕ}
    (openQ : Call p old (.pair req (.bit false)) u)
    (closeQ : Call q (.pair req old) (.pair new (.bit active)) v) :
    (step p q P).Exec (state old true) (state new active) [] (roundFee p q old req req new false active u v 1) := by
  have h := (prepare_exec openQ).draw.seq ((runNode_no P old req).seq (complete_exec closeQ).draw)
  exact h.mono (by unfold roundFee; omega)


def overhead (p q : T) (old req reply new : T) (ask active : Bool) (u v : ℕ) :=
  prepFee p old req ask u+commitPrice q old reply new active v+7

theorem overhead_small {S : Type} {w u v : S → ℕ} {x y z t : S → T} {a b : S → Bool}
    (p q : T) (hx : Small w (fun s=>width (x s))) (hy : Small w (fun s=>width (y s)))
    (hz : Small w (fun s=>width (z s))) (ht : Small w (fun s=>width (t s)))
    (hu : Small w u) (hv : Small w v) :
    Small w (fun s=>overhead p q (x s) (y s) (z s) (t s) (a s) (b s) (u s) (v s)) := by
  have prep := (((Small.const 3).mul hx).add (.const 7)).add (TreeIO.small (b:=a) p hx hy hu)
  have both : Small w (fun s=>width (.pair (z s) (x s))) := by
    simp only [TreeIO.pair_width];exact (hz.add hx).add (.const 1)
  have read := TreeIO.small (b:=b) q both ht hv
  have query := ((((Small.const 3).mul hx).add hz).add (.const 10)).add read
  exact (prep.add ((((hz.add hx).add ((Small.const 4).mul ht)).add (.const 20)).add query)).add (.const 7)

theorem bypass {P : Draw.Block Port} {y : T} :
    (P.again .second).Exec (state y false) (state y false) [] 1 := by
  have h : P.Travel .second (state y false) (state y false) [] 0 := Draw.Runs.refl _ _
  exact h.exit rfl

theorem once {P : Draw.Block Port} {x y : T} {bs : List Bool} {n : ℕ}
    (h : P.Exec (state x true) (state y false) bs n) :
    (P.again .second).Exec (state x true) (state y false) bs (n+2+1) :=
  (h.travel (by nofun)).exit rfl

end BitTape.Suspend
#print axioms BitTape.Suspend.go
#print axioms BitTape.Suspend.overhead_small
