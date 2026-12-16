module

public import BitTapeBlock

@[expose] public section

/-! Static allocation of a block's named ports and of one internal bank.
No added transitions or movement are needed at a layout boundary. -/
namespace BitTape.Mod.Mount

variable {I J A : Type}

def publicPorts (p : Ports I J) : Ports (I ⊕ A) (J ⊕ A) where
  slot
    | .inl i => .inl (p.slot i)
    | .inr a => .inr a
  owner
    | .inl j => (p.owner j).map Sum.inl
    | .inr a => some (.inr a)
  own := by
    rintro (i|a)
    · simp [p.own]
    · rfl
  unique := by
    rintro (j|a) (i|b) h
    · cases e : p.owner j with
      | none => simp [e] at h
      | some t =>
        simp only [e,Option.map_some,Option.some.injEq,Sum.inl.injEq] at h
        subst t
        exact congrArg Sum.inl (p.unique j i e)
    · cases e : p.owner j <;> simp [e] at h
    · cases h
    · cases h; rfl

def block (p : Ports I J) (P : Block I) : Block J where
  Aux := P.Aux
  PC := P.PC
  rule := (publicPorts p).wire P.rule
  start := P.start
  done := P.done
  stopped := (publicPorts p).stopped P.stopped

theorem exec (p : Ports I J) {P : Block I} {m s : Store I Cell} {n : ℕ}
    (h : P.Exec m s n) (base : Store J Cell) :
    (block p P).Exec (p.put base m) (p.put base s) n := by
  have put (v : Store I Cell) :
      (publicPorts (A:=P.Aux) p).put (Block.fill P.Aux base) (Block.fill P.Aux v) =
        Block.fill P.Aux (p.put base v) := by
    funext j
    cases j with
    | inl j => cases e : p.owner j <;> simp [publicPorts,Ports.put,Block.fill,e]
    | inr a => rfl
  have h' := Runs.wire h (publicPorts p) (Block.fill P.Aux base)
  rwa [put,put] at h'

def hidePorts : Ports ((I ⊕ A) ⊕ J) (I ⊕ (A ⊕ J)) where
  slot
    | .inl (.inl i) => .inl i
    | .inl (.inr a) => .inr (.inl a)
    | .inr j => .inr (.inr j)
  owner
    | .inl i => some (.inl (.inl i))
    | .inr (.inl a) => some (.inl (.inr a))
    | .inr (.inr j) => some (.inr j)
  own := by rintro ((i|a)|j) <;> rfl
  unique := by rintro (i|(a|j)) t h <;> cases h <;> rfl

def hide [Fintype A] (P : Block (I ⊕ A)) : Block I where
  Aux := A ⊕ P.Aux
  PC := P.PC
  rule := hidePorts.wire P.rule
  start := P.start
  done := P.done
  stopped := hidePorts.stopped P.stopped

theorem hide_exec [Fintype A] {P : Block (I ⊕ A)} {m s : Store I Cell} {n : ℕ}
    (h : P.Exec (Block.fill A m) (Block.fill A s) n) :
    (hide P).Exec m s n := by
  have put (v : Store I Cell) :
      hidePorts.put (fun _ => []) (Block.fill P.Aux (Block.fill A v)) =
        Block.fill (A ⊕ P.Aux) v := by
    funext j
    rcases j with j|(j|j) <;> rfl
  have h' := Runs.wire h hidePorts (fun _ => [])
  rwa [put,put] at h'

end BitTape.Mod.Mount
