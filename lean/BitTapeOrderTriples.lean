module

public import BitTapeOrderTripleNested
public import BitTapeTemplateFanout

@[expose] public section

/-! Initialize the counters from a retained unary width and erase the
four fixed-width private tapes after either result of the nested scan. -/
namespace BitTape.Order.Triples
open LiteralPublicOrder BitPublicLiftClock
open BitTape.Order.Stream (L word)
open Counter (counter)
open BitPublicOrderClock (Run)

def input (l target : Word) (t d : ℕ) :=
  bank (word l) (word target) (Lift.fuel t) (tally d) []

def output (l target : Word) (t d : ℕ) (result : Option Word) :=
  bank (word l) (word target) (Lift.fuel t) (tally d) (Seed.result result)

def seedPort : Link Template.Fanout.Stack Wide where
  toSlot
    | .src => some (.inl .width)
    | .first => some zero
    | .second => some (raw .w)
    | .third => some (raw .y)
    | _ => none
  fromSlot
    | .inl .width => some .src
    | .inr .zero => some .first
    | .inr (.raw .w) => some .second
    | .inr (.raw .y) => some .third
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i|i) j h
    · cases i with
      | width => cases h; rfl
      | _ => cases h
    · cases i with
      | raw c => cases c <;> cases h <;> rfl
      | zero => cases h; rfl
      | _ => cases h

def zero3 :=
  seedPort.call (Template.Fanout.rule (.bit false) false true false) .start .done
    (Template.Fanout.stopped (.bit false) false true false)

def zeroB := Block.copy zero (raw .b) (by decide)
def boot := zero3.seq zeroB

private def bootPartial (l t : Word) (steps d : ℕ) : Store Wide Cell
  | .inl i => input l t steps d i
  | .inr .zero | .inr (.raw .w) | .inr (.raw .y) => counter d 0
  | _ => []

private theorem zeros_row (d : ℕ) : List.replicate d (.bit false) = counter d 0 := by
  rw [counter,Zero.low_zero]
  simp [bits,List.map_replicate]

theorem init_exec (l t : Word) (steps d : ℕ) :
    boot.Exec (Block.fill Work (input l t steps d)) (stage l t steps d 0 0 0 [] [] [] []) (5*d+8) := by
  have h := Template.Fanout.runs (.bit false) false true false (tally d)
  simp only [tally,List.length_replicate,Template.Fanout.copies,one_mul,ite_true,Bool.false_eq_true,ite_false,
    List.append_nil,zeros_row,Template.Fanout.price] at h
  have stage₀ : zero3.Exec (Block.fill Work (input l t steps d)) (bootPartial l t steps d) (2*d+3) := by
    apply seedPort.invoke (Template.Fanout.stopped (.bit false) false true false) h
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|i) h
      · rfl
      · cases i with
        | raw j => cases j <;> first | rfl | cases h
        | _ => first | rfl | cases h
  have c : zeroB.Exec (bootPartial l t steps d) (stage l t steps d 0 0 0 [] [] [] []) (3*(counter d 0).length+4) :=
    Block.copy_exec zero (raw .b) (by decide) rfl rfl rfl (by
      rintro (i|i) h
      · rfl
      · cases i with
        | raw j => cases j <;> first | rfl | exact (h rfl).elim
        | active j => cases j <;> rfl
        | _ => rfl)
  rw [Counter.counter_length] at c
  exact (stage₀.seq c).mono (by omega)

def clear (i : Wide) := Block.clear i

def finalize := (clear (raw .w)).seq ((clear (raw .y)).seq ((clear (raw .b)).seq (clear zero)))

theorem finish_exec (l t : Word) (steps d : ℕ) (r : Option Word) :
    finalize.Exec (stage l t steps d 0 0 0 [] [] [] (Seed.result r))
      (Block.fill Work (output l t steps d r)) (4*d+11) := by
  let m := stage l t steps d 0 0 0 [] [] [] (Seed.result r)
  let m₁ := Function.update m (raw .w) []
  let m₂ := Function.update m₁ (raw .y) []
  let m₃ := Function.update m₂ (raw .b) []
  let m₄ := Function.update m₃ zero []
  have h₁ : (clear (raw .w)).Exec m m₁ ((counter d 0).length+2) :=
    Block.clear_exec _ rfl (by simp [m₁]) (by intro i j; simp [m₁,j])
  have h₂ : (clear (raw .y)).Exec m₁ m₂ ((counter d 0).length+2) :=
    Block.clear_exec _ rfl (by simp [m₂]) (by intro i j; simp [m₂,j])
  have h₃ : (clear (raw .b)).Exec m₂ m₃ ((counter d 0).length+2) :=
    Block.clear_exec _ rfl (by simp [m₃]) (by intro i j; simp [m₃,j])
  have h₄ : (clear zero).Exec m₃ m₄ ((counter d 0).length+2) :=
    Block.clear_exec _ rfl (by simp [m₄]) (by intro i j; simp [m₄,j])
  have layout : m₄=Block.fill Work (output l t steps d r) := by
    funext j
    rcases j with j|j
    · cases j <;> rfl
    · cases j with
      | raw i => cases i <;> rfl
      | active i => cases i <;> rfl
      | _ => rfl
  rw [layout] at h₄
  simp only [Counter.counter_length] at h₁ h₂ h₃ h₄
  exact (h₁.seq (h₂.seq (h₃.seq h₄))).mono (by omega)

def program (P : Block Seed.Port) := Mod.Mount.hide (boot.seq ((outer P).seq finalize))
def block := program Seed.block

def genericPrice (C d debit : ℕ) : ℕ := outerFee C d*debit+9*d+21
def price (d debit : ℕ) : ℕ := genericPrice 5000000 d debit

theorem generic {P : Block Seed.Port} {l target : Word} {t d C : ℕ}
    {test : Word→Word→Word→Run (Option Word)} (h : Correct P l target t d C test) (A : ℕ) :
    (program P).Exec (input l target t d) (output l target t d (triplesRun A d test).1)
      (genericPrice C d (triplesRun A d test).2) := by
  have boot := init_exec l target t d
  have run := outer_exec h A
  have exit := finish_exec l target t d (triplesRun A d test).1
  apply Mod.Mount.hide_exec
  refine (boot.seq (run.seq exit)).mono ?_
  unfold genericPrice
  omega

theorem exec (A : ℕ) (l target : Word) (t : ℕ) (pos : 0<l.length) (ht : target.length=l.length) :
    let run := triplesRun A l.length (seedRun A l target t)
    block.Exec (input l target t l.length) (output l target t l.length run.1) (price l.length run.2) := by
  have h : Correct Seed.block l target t l.length 5000000 (seedRun A l target t) := by
    constructor
    · intro w y b hw hy hb
      exact Seed.exec A l target t w y b pos ht hw hy hb
    · intro w y b hw hy hb r hit
      exact Seed.present pos ht hw hy hb hit
  exact generic h A

theorem paid (A : ℕ) (l target : Word) (t : ℕ) (pos : 0<l.length) (ht : target.length=l.length) :
    let run := triplesRun A l.length (seedRun A l target t)
    block.Paid (input l target t l.length) (output l target t l.length run.1) (2*price l.length run.2) :=
  (exec A l target t pos ht).paid

end BitTape.Order.Triples
#print axioms BitTape.Order.Triples.paid
