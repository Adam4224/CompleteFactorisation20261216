module

public import BitTapeSubcall
public import BitTapeDrawBlock

@[expose] public section

namespace BitTape.Link
variable {I J : Type} (p : Link I J) {xs : List Bool}
variable [Fintype I] {P : Draw.Block I} {x y : Store I Cell} {n : ℕ}

def drawSub (P : Draw.Block I) : Draw.Block J :=
  (p.extend P.Aux).drawCall P.rule P.start P.done P.stopped

theorem drawRun (h : P.Exec x y xs n) {m s : Store J Cell}
    (before : ∀ i,x i=p.get m i) (after : ∀ i,y i=p.get s i)
    (unchanged : ∀ j,p.fromSlot j=none → m j=s j) :
    (p.drawSub P).Exec m s xs n := by
  apply (p.extend P.Aux).drawInvoke P.stopped h
  · rintro (i|a)
    · exact before i
    · rfl
  · rintro (i|a)
    · exact after i
    · rfl
  · intro j e; apply unchanged j; simpa [extend] using e

end BitTape.Link
#print axioms BitTape.Link.drawRun
