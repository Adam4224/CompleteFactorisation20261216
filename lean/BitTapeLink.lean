module

public import BitTapeBlock

@[expose] public section

/-! Partial static bindings of a routine's tapes to its caller.
An unbound local tape gets its own scratch tape. Unbound caller tapes
keep their contents. -/
namespace BitTape

structure Link (I J : Type) where
  toSlot : I → Option J
  fromSlot : J → Option I
  forward : ∀ i j, toSlot i = some j → fromSlot j = some i
  backward : ∀ j i, fromSlot j = some i → toSlot i = some j

namespace Link
variable {I J Q : Type} (p : Link I J)

def ports : Ports I (J ⊕ I) where
  slot i := match p.toSlot i with
    | some j => .inl j
    | none => .inr i
  owner
    | .inl j => p.fromSlot j
    | .inr i => match p.toSlot i with
      | some _ => none
      | none => some i
  own := by
    intro i
    cases h : p.toSlot i with
    | none => simp [h]
    | some j => exact p.forward i j h
  unique := by
    rintro (j|t) i h
    · simp only [p.backward j i h]
    · cases e : p.toSlot t with
      | none =>
        simp only [e,Option.some.injEq] at h
        subst i
        simp [e]
      | some j => simp [e] at h

def get (m : Store J Cell) (i : I) : List Cell :=
  match p.toSlot i with
  | none => []
  | some j => m j

theorem place {m b : Store J Cell} {x : Store I Cell} (localEq : ∀ i,x i=p.get m i)
    (unchanged : ∀ j,p.fromSlot j=none → b j=m j) :
    p.ports.put (Block.fill I b) x = Block.fill I m := by
  funext t
  cases t with
  | inl j =>
    cases h : p.fromSlot j with
    | none => exact (p.ports.untouched _ _ (j:=.inl j) h).trans (unchanged j h)
    | some i =>
      simp only [Ports.put,ports,h,localEq,get,p.backward j i h,Block.fill]
  | inr i =>
    cases e : p.toSlot i <;> simp only [Ports.put,ports,e,localEq,get,Block.fill]

variable [Fintype I] [Fintype Q] [DecidableEq Q]
variable {P : Rule I Cell Q} {q r : Q} {x y : Store I Cell} {n : ℕ}

def call (P : Rule I Cell Q) (q r : Q) (stop : Stopped P r) : Block J where
  Aux := I
  PC := Q
  rule := p.ports.wire P
  start := q
  done := r
  stopped := p.ports.stopped stop

theorem invoke (stop : Stopped P r) (h : Runs P q x r y n) {m s : Store J Cell}
    (before : ∀ i,x i=p.get m i) (after : ∀ i,y i=p.get s i)
    (unchanged : ∀ j,p.fromSlot j=none → m j=s j) :
    (p.call P q r stop).Exec m s n := by
  have a := h.wire p.ports (Block.fill I m)
  rw [p.place before (fun _ _ => rfl),p.place after unchanged] at a
  exact a

end Link
end BitTape
#print axioms BitTape.Link.invoke
