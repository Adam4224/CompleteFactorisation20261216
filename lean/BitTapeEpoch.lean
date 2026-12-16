module

public import BitTapeArenaLimit
public import BitTapeStatusProgram
public import BitXHeapInvocation

@[expose] public section

/-! A tape implementation of a bounded heap invocation. The functions input and
output describe external tape encodings. The physical block itself is fixed.
Its coin transcript and factor agree with the logical interpreter even if
the last step exhausts the allowance. -/
namespace BitTape
open BitXHeap (Program)
variable {r l : ℕ} {I : Type}

def invoice (P : Program r l) (N j f : ℕ) (w : List Bool) :=
  BitXStop.bill (BitXHeap.step P) (BitXHeap.start P N j) f w

structure Epoch (P : Program r l) (I : Type) where
  block : Draw.Block I
  input : ℕ → ℕ → ℕ → Store I Cell
  output : ℕ → Option ℕ → Store I Cell
  status : I
  flag : ∀ N d, output N d status=[.bit d.isSome]
  price : ℕ → ℕ → ℕ → ℕ
  exec : ∀ N j f w, f≤List.length w →
    let z := invoice P N j f w
    block.Exec (input N j f) (output N z.result) (w.take z.draws) (price N j f)

namespace Epoch
open BitZFair (readPrefix)
variable {P : Program r l}

theorem spent (P : Program r l) (N j f : ℕ) (w : List Bool) :
    (invoice P N j f w).draws ≤ (invoice P N j f w).paid ∧ (invoice P N j f w).paid ≤ f := by
  unfold invoice BitXStop.bill
  rw [BitEpochCostCutoff.run_trace]
  exact BitEpochCostCutoff.within _ _

theorem monotone (x y f a : ℕ) (le : a≤f) :
    Arena.Meter.cost x y f a≤Arena.Meter.cost x y f f := by
  unfold Arena.Meter.cost Arena.bodyCost Arena.work Arena.tick Arena.price
  gcongr

def unary (P : Program r l) : Epoch P (Arena.Meter.Port r) where
  block := Arena.Meter.program P
  input := Arena.Meter.input P
  output := Arena.Meter.result r
  status := some .flag
  flag := by intros; rfl
  price N j f := Arena.Meter.cost N.size j.size f f
  exec N j f w room :=
    (Arena.Meter.exec P N j f w room).mono (monotone _ _ _ _ (spent P N j f w).2)

theorem covers_take {w : Stream} {p : ℕ} {x : List Bool} (h : Draw.Covers w p x) (n : ℕ) :
    Draw.Covers w p (x.take n) :=
  (Draw.covers_append.mp (by rwa [List.take_append_drop] :
    Draw.Covers w p (x.take n ++ x.drop n))).1

theorem coins (w : Stream) (f n : ℕ) : Draw.Covers w 0 ((readPrefix f w).take n) := by
  apply covers_take
  unfold readPrefix
  rw [Fair.covers_ofFn]
  funext i; simp [BitZFair.cut,Fair.drop]

variable (A : Epoch P I)

def time (N j f : ℕ) := 2*A.price N j f

def event (N j f : ℕ) := Status.Program.accepts A.block A.status (A.input N j f) (A.time N j f)

theorem event_iff (N j f : ℕ) (w : Stream) :
    w∈A.event N j f ↔ (invoice P N j f (readPrefix f w)).result.isSome=true := by
  have a := A.exec N j f (readPrefix f w) (by simp [readPrefix])
  rw [event,time,Status.Program.accepts_iff _ _ a (coins w f _) le_rfl,A.flag]
  simp

end Epoch
end BitTape
#print axioms BitTape.Epoch.event_iff
