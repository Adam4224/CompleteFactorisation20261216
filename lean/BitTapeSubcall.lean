module

public import BitTapeLink

@[expose] public section

/-! A compound block is callable through exactly the same named
tapes as its components. The caller cannot address its private bank. -/
namespace BitTape.Link
variable {I J : Type} (p : Link I J)

def extend (A : Type) : Link (I ⊕ A) J where
  toSlot
    | .inl i => p.toSlot i
    | .inr _ => none
  fromSlot j := (p.fromSlot j).map Sum.inl
  forward := by
    rintro (i|a) j h
    · simp only [p.forward i j h,Option.map_some]
    · contradiction
  backward := by
    intro j t h
    cases e : p.fromSlot j with
    | none => simp [e] at h
    | some i =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst t
      exact p.backward j i e

variable [Fintype I] {P : Block I} {x y : Store I Cell} {n : ℕ}

def subcall (P : Block I) : Block J :=
  (p.extend P.Aux).call P.rule P.start P.done P.stopped

theorem subrun (h : P.Exec x y n) {m s : Store J Cell}
    (before : ∀ i,x i=p.get m i) (after : ∀ i,y i=p.get s i)
    (unchanged : ∀ j,p.fromSlot j=none → m j=s j) :
    (p.subcall P).Exec m s n := by
  apply (p.extend P.Aux).invoke P.stopped h
  · rintro (i|a)
    · exact before i
    · rfl
  · rintro (i|a)
    · exact after i
    · rfl
  · intro j e; apply unchanged j; simpa [extend] using e

end BitTape.Link
#print axioms BitTape.Link.subrun
