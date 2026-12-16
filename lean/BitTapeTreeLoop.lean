module

public import BitTapeTreeStep

@[expose] public section

/-! Iterate a fixed local routine. A path of t calls with binary trees
and evaluator visit counts bounded by w costs t times a fixed polynomial
in w, even if the caller retains other data much larger than w. -/
noncomputable section
namespace BitTape.TreeIO
open BitXCode (T)
open BitYCost (Call)
open BitYFeasible (Small)
set_option maxHeartbeats 1700000

structure Frame where
  x : T
  y : T
  b : Bool
  n : ℕ

def loadSize (s : Frame) := width s.x+width s.y+s.n

theorem each (p : T) : ∃ d : ℕ, ∀ x y b n, bill p x y b n+2≤(width x+width y+n+2)^d := by
  have a : Small loadSize (fun s => width s.x) := Small.scale.mono fun s => by unfold loadSize;omega
  have c : Small loadSize (fun s => width s.y) := Small.scale.mono fun s => by unfold loadSize;omega
  have t : Small loadSize Frame.n := Small.scale.mono fun s => by unfold loadSize;omega
  obtain ⟨d,h⟩ := (small (b:=Frame.b) p a c t).add (.const 2)
  exact ⟨d,fun x y b n => h ⟨x,y,b,n⟩⟩

def fee (p : T) (w : ℕ) := (w+2)^(each p).choose

inductive Path (p : T) (w : ℕ) : T → T → ℕ → Prop where
  | last {x y n t} (step : Call p x (.pair y (.bit false)) n)
      (le : width x+width y+n≤w) (pos : 0<t) : Path p w x y t
  | next {x y z n t} (step : Call p x (.pair y (.bit true)) n)
      (le : width x+width y+n≤w) (tail : Path p w y z t) : Path p w x z (t+1)

def loop (p : T) := (body p).loop .second

theorem pay {p x y : T} {t w : ℕ} (h : Path p w x y t) :
    (loop p).Exec (state x true) (state y false) (t*fee p w+1) := by
  have bound (x y : T) (b : Bool) (n : ℕ) (le : width x+width y+n≤w) :
      bill p x y b n+2 ≤ fee p w :=
    ((each p).choose_spec x y b n).trans (Nat.pow_le_pow_left (by omega) _)
  induction h with
  | @last x y n t h l r =>
    have s := Block.exit (body p) (i:=.second) (m:=state y false) (by rfl)
    exact ((one h).iter (by nofun) s).mono
      (Nat.add_le_add_right ((bound _ _ false _ l).trans (Nat.le_mul_of_pos_left _ r)) _)
  | next h l _ ih =>
    apply ((one h).iter (by nofun) ih).mono
    rw [Nat.succ_mul]
    have := bound _ _ true _ l
    omega

end BitTape.TreeIO
#print axioms BitTape.TreeIO.pay
