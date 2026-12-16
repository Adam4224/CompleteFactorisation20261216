module

public import BitTapePrivateCaptureSlot
public import BitTapePrivateSourceChildBudget

@[expose] public section

/-! A short deterministic prepare and commit surround each actual
fair callback. The callback's tariff is added to one local polynomial. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T)
open BitYCost (Call)
open TreeIO (state width)
open BitYFeasible (Small)
open BitYBackend (Rate Cost)
set_option maxHeartbeats 2600000

theorem uniform_small (p q : T) : Small Source.Load.size fun s=>
    Suspend.overhead p q s.x s.a s.b s.y s.start s.stop s.u s.v := by
  have h := Small.scale (w:=Source.Load.size)
  exact Suspend.overhead_small p q
    (h.mono (by intro s; unfold Source.Load.size; omega))
    (h.mono (by intro s; unfold Source.Load.size; omega))
    (h.mono (by intro s; unfold Source.Load.size; omega))
    (h.mono (by intro s; unfold Source.Load.size; omega))
    (h.mono (by intro s; unfold Source.Load.size; omega))
    (h.mono (by intro s; unfold Source.Load.size; omega))

def localFare (p q : T) (X : ℕ) := (X+2)^Classical.choose (uniform_small p q)

theorem local_rate {X : ℕ→Type} {S : Cost X} (p q : T) (h : Rate 0 S) :
    Rate 0 (fun N x=>localFare p q (S N x)) :=
  (h.add (Rate.c 2)).pow _

theorem local_paid (p q : T) (x a b y : T) (s t : Bool) (u v W : ℕ)
    (fit : width x+width a+width b+width y+u+v≤W) :
    Suspend.overhead p q x a b y s t u v≤localFare p q W :=
  (Classical.choose_spec (uniform_small p q) ⟨x,a,b,y,s,t,u,v⟩).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right fit 2) _)

theorem idle_paid {p q x y : T} {u v W : ℕ} (P : Draw.Block Pair.Port)
    (a : Call p x (.pair .nil .nil) u)
    (b : Call q (.pair .nil x) (.pair y (.bit true)) v)
    (fit : width x+2+width y+u+v≤W) :
    (Suspend.step p q P).Exec (state x true) (state y true) [] (localFare p q W) := by
  have h := local_paid p q x .nil .nil y false true u v W (by simp only [TreeIO.nil_width];omega)
  exact (Suspend.idle P a b).mono h

theorem go_paid {p q x a b y : T} {u v W n : ℕ} {coins : List Bool} {P : Draw.Block Pair.Port}
    (prep : Call p x (.pair a (.bit true)) u) (got : P.Exec (state a true) (state b false) coins n)
    (commit : Call q (.pair b x) (.pair y (.bit true)) v)
    (fit : width x+width a+width b+width y+u+v≤W) :
    (Suspend.step p q P).Exec (state x true) (state y true) coins (localFare p q W+n) := by
  have h := local_paid p q x a b y true true u v W fit
  exact (Suspend.go prep got commit).mono (by unfold Suspend.roundFee; unfold Suspend.overhead at h; omega)

end BitTape.Private.Capture.Slot
