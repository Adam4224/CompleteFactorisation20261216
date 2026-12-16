module

public import BitTapeTreeWrite

@[expose] public section

/-! Reclaim the whole local heap after each call, preserving only the
next serialized tree and one branch bit. No global table is touched. -/
namespace BitTape.TreeIO
open BitXCode (T num)
open BitYCost (Call)
open BitYFeasible (Small)
open BitTape.Compact (bin)
open BitTape.Pair (Port setup)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def tape (x : T) := bits (word x)
def state (x : T) (b : Bool) := setup (tape x) [] [] (bin b.toNat)

theorem bin_token (x : T) : bin (token x)=tape x := by
  rw [Compact.bin,encode_token];rfl
@[simp] theorem tape_len (x : T) : (tape x).length=width x := by simp [tape,bits,width]

noncomputable section
def body (p : T) := (((Block.clear (Port.second)).seq (Pair.block (call p))).seq
  (Block.clear .x)).seq (Block.move .first .x (by nofun))
def bill (p x y : T) (b : Bool) (n : ℕ) :=
  3+1+Pair.cost (token x) 0 (BitZGate.fuel (call p) (token x) 0 (visits x y n))
    (token y) b.toNat+1+(width x+2)+1+(4*width y+7)

theorem one {p x y : T} {b : Bool} {n : ℕ} (h : Call p x (.pair y (.bit b)) n) :
    (body p).Exec (state x true) (state y b) (bill p x y b n) := by
  have r := Pair.exec (counted h)
  rw [Pair.input,Pair.output,bin_token,bin_token] at r
  have a := Block.clear_exec (m:=state x true) (s:=setup (tape x) (bin 0) [] [])
    (a:=bin 1) .second rfl rfl (by intro j e;cases j <;> first | rfl | cases (e rfl))
  let t := setup [] [] (tape y) (bin b.toNat)
  have u := Block.clear_exec (m:=setup (tape x) [] (tape y) (bin b.toNat)) (s:=t)
    (a:=tape x) .x rfl rfl (by intro j e;cases j <;> first | rfl | cases (e rfl))
  have v := Block.move_exec (m:=t) (s:=state y b) (a:=tape y) .first .x (by nofun)
    rfl rfl rfl rfl (by intro j e f;cases j <;> first | rfl | cases (e rfl) | cases (f rfl))
  rw [tape_len] at u v
  rw [show (bin 1).length=1 from rfl] at a
  exact ((a.seq r).seq u).seq v

theorem small {S : Type} {w n : S → ℕ} {x y : S → T} {b : S → Bool} (p : T)
    (a : Small w (fun s => width (x s))) (d : Small w (fun s => width (y s))) (t : Small w n) :
    Small w (fun s => bill p (x s) (y s) (b s) (n s)) := by
  have ax : Small w (fun s => (token (x s)).size) := by simpa only [size] using a
  have dy : Small w (fun s => (token (y s)).size) := by simpa only [size] using d
  have bit : Small w (fun s => (b s).toNat.size) :=
    (Small.const 1).mono (by intro s;cases b s <;> decide)
  have v := ((((Small.const 40).mul a).add ((Small.const 40).mul d)).add t).add (.const 40)
  have f := ((((((Small.const (BitXCursor.Heap.mountOps (call p)).length).add
    ((Small.const 9).mul ax)).add (.const (11*Nat.size 0))).add (.const 15)).add (.const 12)).add
    (.const 8)).add (((Small.const 93).mul v).add (.const 6))
  have price := Pair.price_small (N:=fun s => token (x s)) (k:=fun _ => 0)
    (a:=fun s => token (y s)) (b:=fun s => (b s).toNat) ax (.const _) f dy bit
  exact (((((Small.const (3+1)).add price).add (.const 1)).add (a.add (.const 2))).add
    (.const 1)).add (((Small.const 4).mul d).add (.const 7))

end
end BitTape.TreeIO
#print axioms BitTape.TreeIO.one
#print axioms BitTape.TreeIO.small
