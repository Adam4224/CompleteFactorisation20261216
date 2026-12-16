module

public import BitTapePreHitMainActual
public import BitTapeRationalTrialFair

@[expose] public section

/-! Attach mark and field setup directly to the full physical sampler,
selection, chronological product and rational reconstruction path. -/
noncomputable section
namespace BitTape.PreHit.Main.Joined
open BitYBackend (Call Final Rate)
open BitTape.Pick
open BitTape.Pick.Finish (m n)
open BitTape.Pick.Live (actual)
open BitTape.Rational
open BitTape.Law (seeds)
open SparseSolverField (width)
open LateAuxiliarySchedule (base)
open BitSparseCost (front canonical)
open Exact (first widthKey)
open KalaiExactCoin (Word value encode)
open LiteralSparsePacket (write)
open Filter
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 200000
variable {k N j : ℕ} {tail : List Bool}

abbrev Stack := Rational.Trial.Stack

def link : Link Pipeline.Stack Stack where
  toSlot i := some (.inl (.inl (.inl i)))
  fromSlot
    | .inl (.inl (.inl i)) => some i
    | _ => none
  forward := by intro i j h;cases h;rfl
  backward := by rintro (((j|j)|j)|j) i h <;> cases h; rfl

def prepare := link.drawSub (Mark.block.seq AutoField.prepare.draw)
def program := prepare.seq Rational.Trial.program

variable (z : Final k N)
def initial := Rational.Trial.bank z.call
  (Finish.bank (Join.mount z.call.archive (Content.body z.call.archive) z.scalars
    (Exact.initial z.call z.call.mark)) N z.start []) [] [] []

def pre (x : Call k N) :=
  Mark.price x.mark (widthKey x) + 1 + FieldSearch.ticks (m x)
def steps := pre z.call + 1 + Rational.Trial.steps z.call z.scalars

theorem prepared (b : Word z.call.mark) (i : Fin z.call.rows) (hi : i.val=value z.call.mark b) :
    prepare.Exec (initial z)
      (Rational.Trial.initial z.call (Exact.first i) i z.scalars z.start)
      (encode z.call.mark b) (pre z.call) := by
  have pos : 0 < m z.call := Fintype.card_pos_iff.mpr ⟨i⟩
  let a := BitTape.Trial.matrix (front (actual z.call)) (widthKey z.call)
  have h := Mark.feed (m:=m z.call) (n:=n z.call) (w:=widthKey z.call) b a
  rw [←hi] at h
  have u := h.seq (AutoField.prepare_exec pos (n z.call) (widthKey z.call) i.val a).draw
  rw [List.append_nil] at u
  apply link.drawRun u
  · intro l;rfl
  · intro l;rfl
  · rintro (((l|l)|l)|l) hx
    · cases hx
    · cases l <;> rfl
    · cases l <;> rfl
    · cases l <;> rfl

def result (i : Fin z.call.rows) (t : Finish.packet z.call) :=
  Rational.Trial.result z.call (Exact.first i) i z.scalars 0 z.start
    (seeds (Exact.first i) (actual z.call) t)

theorem run (big : 1<N) (good : Build.Live.Ready z.call)
    (ord : (z.scalars.map Prod.fst).Pairwise (·<·))
    (b : Word z.call.mark) (i : Fin z.call.rows) (hi : i.val=value z.call.mark b)
    (t : Finish.packet z.call) :
    program.Exec (initial z) (result z i t) (encode z.call.mark b ++ write t) (steps z) :=
  (prepared z b i hi).seq (Rational.Trial.run z.call (Exact.first i) i z.scalars
    big good 0 z.start t ord z.indices)

theorem exec (big : 1<N) (good : Build.Live.Ready z.call)
    (ord : (z.scalars.map Prod.fst).Pairwise (·<·))
    (paid : Main.Stage.Paid z.call z.call.mark tail) :
    ∃ (b : Word z.call.mark) (i : Fin z.call.rows) (t : Finish.packet z.call),
      z.call.tail=encode z.call.mark b ++ write t ++ tail ∧ i.val=value z.call.mark b ∧
      (canonical (Exact.first i) (actual z.call) i (seeds (Exact.first i) (actual z.call) t)).reply=
        some z.call.payload ∧
      program.Exec (initial z) (result z i t) (encode z.call.mark b ++ write t) (steps z) := by
  obtain ⟨b,i,t,word,mark,reply⟩ := Exact.sample z.call paid
  exact ⟨b,i,t,word,mark,reply,run z big good ord b i mark t⟩

end BitTape.PreHit.Main.Joined
#print axioms BitTape.PreHit.Main.Joined.exec
