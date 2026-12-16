module

public import BitTapeOrderFieldInitPad

@[expose] public section

/-! Startup for the streamed field evaluator. The wide tails are built
from the original low word and the two leading constants are supplied
by the fixed control and the retained leading coefficient. -/
namespace BitTape.Order.Field
open LiteralPublicOrder (Word initial)
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term)
open BitTape.Order.Lift (Slot Mem put call call_run cp cp_run lit literal)
open MainInternalRequestLoop (Atom)
open BitPublicOrderClock (width)
variable {N : ℕ}

def reverseLeading := call (Stream.Shift.action (.turn true)) 11 10 12
def prependLeading := call (Stream.Shift.action (.turn false)) 10 8 12

def init := (cp 2 10).seq (InitPad.block.seq ((lit 3 (record 1)).seq
  ((lit 4 (record 1)).seq ((cp 6 11).seq (reverseLeading.seq (prependLeading.seq (lit 9 (term (-1)))))))))

def initPrice (l : Word) (a : ℤ) := 100*((word l).length+width a+1)

theorem init_le (l : Word) (a : ℤ) : initPrice l a≤100*((word l).length+width a+1) := le_rfl

private theorem initial_word {d : ℕ} (pos : 0<d) (a : ℤ) :
    word (initial d a)=record a++InitPad.zeros (d-1) := by
  cases d with
  | zero => omega
  | succ d => simp [initial,InitPad.zeros]

theorem init_exec (l : Word) (a : ℤ) (m : ZMod N) (xs : List Atom) (pos : 0<l.length) :
    init.Exec (input l a m xs) (running l a m xs (initial l.length 1) (initial l.length 1)) (initPrice l a) := by
  let z := InitPad.zeros (l.length-1)
  let d₀ := input l a m xs
  let d₁ := put d₀ 10 (word l)
  let d₂ := InitPad.staged d₁ z
  let d₃ := put d₂ 3 (record 1++z)
  let d₄ := put d₃ 4 (record 1++z)
  let d₅ := put d₄ 11 (term a)
  let d₆ := put (put d₅ 11 []) 10 (record a).reverse
  let d₇ := put (put d₆ 10 []) 8 (record a++z)
  let d₈ := put d₇ 9 (term (-1))
  have boot := cp_run 2 10 d₀ (word l)
  have pad := InitPad.exec d₁ l pos (by rfl) (by rfl) (by rfl) (by rfl)
  have p := literal 3 d₂ (record 1) z (by rfl)
  have v := literal 4 d₃ (record 1) z (by rfl)
  have base := cp_run 6 11 d₄ (term a)
  have rev0 := Stream.Shift.close_exec a [] []
  rw [List.append_nil] at rev0
  have rev : reverseLeading.Exec d₅ d₆ (width a+1) := by
    apply call_run rev0 11 10 12 _ _ (by decide) rfl rfl rfl rfl rfl rfl
    intro j a b c
    simp [d₆,put,a,b]
  have first := Stream.Shift.turn_exec (record a).reverse z []
  rw [List.reverse_reverse,List.length_reverse] at first
  have push : prependLeading.Exec d₆ d₇ ((record a).length+1) := by
    apply call_run first 10 8 12 _ _ (by decide) rfl rfl rfl rfl rfl rfl
    intro j a b c
    simp [d₇,put,a,b]
  have endRun := literal 9 d₇ (term (-1)) [] (by rfl)
  rw [List.append_nil] at endRun
  have layout : d₈=running l a m xs (initial l.length 1) (initial l.length 1) := by
    simp only [running,initial_word pos]
    funext j
    by_cases a : j=3
    · subst j; rfl
    by_cases b : j=4
    · subst j; rfl
    by_cases c : j=8
    · subst j; rfl
    by_cases d : j=9
    · subst j; rfl
    by_cases e : j=10
    · subst j; rfl
    by_cases f : j=11
    · subst j; rfl
    simp [d₈,d₇,d₆,d₅,d₄,d₃,d₂,d₁,d₀,InitPad.staged,put,a,b,c,d,e,f]
  rw [←layout]
  refine (boot.seq (pad.seq (p.seq (v.seq (base.seq (rev.seq (push.seq endRun))))))).mono ?_
  have len := InitPad.count_le l
  have one : (record 1).length=3 := by decide
  have neg : (term (-1)).length=2 := by decide
  have lead : (term a).length=width a := by simp [width]
  simp only [initPrice,InitPad.fee,one,neg,lead,Stream.record_length]
  omega

end BitTape.Order.Field
#print axioms BitTape.Order.Field.init_exec
