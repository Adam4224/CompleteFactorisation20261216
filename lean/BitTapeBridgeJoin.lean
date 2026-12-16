module

public import BitTapeBridgeLocal
public import BitTapePackInterface
public import BitTapePreHitMainFront

@[expose] public section

/-! Hide the private and public temporary tapes. Only the compact
registers and the solver bank are externally observable. All three
direct exits reach the same factor register. -/
noncomputable section
namespace BitTape.Bridge
open Packing
open PreHit.Main
open BitTape.Compact (bin)
set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 200000
namespace Join
variable {J : Type} [Fintype J]

abbrev Box (J : Type) := Compact.Stack ⊕ (Packing.Input ⊕ J)
abbrev Full (J : Type) := Compact.Stack ⊕ J

def pack : Link (Packing.Input ⊕ J) (Box J) where
  toSlot i := some (.inr i)
  fromSlot
    | .inr i => some i
    | _ => none
  forward := by intro i j e;cases e;rfl
  backward := by rintro (j|j) i h <;> cases h;rfl

def lift : Link Port (Box J) where
  toSlot
    | .inl i => some (.inl i)
    | .inr i => some (.inr (.inl i))
  fromSlot
    | .inl i => some (.inl i)
    | .inr (.inl i) => some (.inr i)
    | _ => none
  forward := by rintro (i|i) j e <;> cases e <;> rfl
  backward := by rintro (j|j|j) i e <;> cases e <;> rfl

def hide : Link (Box J) (Full J) where
  toSlot
    | .inl i => some (.inl i)
    | .inr (.inr i) => some (.inr i)
    | _ => none
  fromSlot
    | .inl i => some (.inl i)
    | .inr i => some (.inr (.inr i))
  forward := by rintro (i|i|i) j e <;> cases e <;> rfl
  backward := by rintro (j|j) i e <;> cases e <;> rfl

def stop : Draw.Block (Box J) := (Order.Control.one (fun _ _=>.stay)).draw
def early (v : View (Box J) Cell) := (v (.inl .d)).isSome
def inside (B : Draw.Block Port) (P : Block (Packing.Input ⊕ J)) :=
  (lift.drawSub B).seq (Draw.Block.choose early stop (pack.drawSub P.draw))
def combine (B : Draw.Block Port) (P : Block (Packing.Input ⊕ J)) := hide.drawSub (inside B P)

def box (c : Local) (a : Store Packing.Input Cell) (x : Store J Cell) : Store (Box J) Cell
  | .inl i => c i
  | .inr (.inl i) => a i
  | .inr (.inr i) => x i

variable {B : Draw.Block Port} {P : Block (Packing.Input ⊕ J)} {u : List Bool} {i j : ℕ}

theorem run_local {c c' : Local} {a a' : Store Packing.Input Cell}
    (h : B.Exec (bank c a) (bank c' a') u i) :
    (lift.drawSub B).Exec (box c a (fun _ : J=>[])) (box c' a' (fun _=>[])) u i :=
  lift.drawRun h (by rintro (q|q) <;> rfl) (by rintro (q|q) <;> rfl)
    (by rintro (q|q|q) e <;> first | rfl | cases e)

theorem run_pack (c : Local) {a : Store Packing.Input Cell} {x : Store J Cell}
    (h : P.Exec (Sum.elim a (fun _=>[])) (Sum.elim (fun _=>[]) x) j) :
    (pack.drawSub P.draw).Exec (box c a (fun _=>[])) (box c (fun _=>[]) x) [] j :=
  pack.drawRun h.draw (by rintro (q|q) <;> rfl) (by rintro (q|q) <;> rfl)
    (by rintro (q|q|q) e <;> first | rfl | cases e)

theorem direct (P : Block (Packing.Input ⊕ J)) {c c' : Local} {m v : Store (Full J) Cell}
    (mc : ∀ i, m (.inl i)=c i) (mx : ∀ i,m (.inr i)=[])
    (vc : ∀ i, v (.inl i)=c' i) (vx : ∀ i,v (.inr i)=[])
    (h : B.Exec (bank c (fun _=>[])) (bank c' (fun _=>[])) u i)
    (yes : c' .d ≠ []) : (combine B P).Exec m v u (i+4) := by
  let y := box c' (fun _=>[]) (fun _ : J=>[])
  have test : early (peek y)=true := by
    change (c' .d).head?.isSome=true
    cases e : c' .d with
    | nil => exact (yes e).elim
    | cons => rfl
  have finish : stop.Exec y y [] 1 := (Order.Control.exec _ _ _ (by intro q;rfl)).draw
  have seq := (run_local (J:=J) h).seq (Draw.Block.choose_yes (D:=pack.drawSub P.draw) test finish)
  rw [List.append_nil] at seq
  exact hide.drawRun (P:=inside B P) seq
    (by rintro (q|q|q);exact (mc q).symm;rfl;exact (mx q).symm)
    (by rintro (q|q|q);exact (vc q).symm;rfl;exact (vx q).symm)
    (by rintro (q|q) e <;> cases e)

theorem solve {c c' : Local} {a : Store Packing.Input Cell} {x : Store J Cell}
    {m v : Store (Full J) Cell}
    (mc : ∀ i, m (.inl i)=c i) (mx : ∀ i,m (.inr i)=[])
    (vc : ∀ i, v (.inl i)=c' i) (vx : ∀ i,v (.inr i)=x i)
    (h : B.Exec (bank c (fun _=>[])) (bank c' a) u i) (no : c' .d = [])
    (p : P.Exec (Sum.elim a (fun _=>[])) (Sum.elim (fun _=>[]) x) j) :
    (combine B P).Exec m v u (i+j+3) := by
  have test : early (peek (box c' a (fun _ : J=>[])))=false := by
    change (c' .d).head?.isSome=false
    rw [no];rfl
  have seq := (run_local (J:=J) h).seq (Draw.Block.choose_no (P:=stop) test (run_pack c' p))
  rw [List.append_nil] at seq
  exact hide.drawRun (P:=inside B P) (seq.mono (show i+1+(j+2) ≤ i+j+3 by omega))
    (by rintro (q|q|q);exact (mc q).symm;rfl;exact (mx q).symm)
    (by rintro (q|q|q);exact (vc q).symm;rfl;exact (vx q).symm)
    (by rintro (q|q) e <;> cases e)
end Join

def join (B : Draw.Block Port) (P : Block Packing.Wide) : Draw.Block Front.Wide :=
  Join.combine B P

variable {k N i j : ℕ} {B : Draw.Block Port} {P : Block Packing.Wide}
  {u : List Bool} {c : Local} {x : BitXCode.T}

theorem join_direct {d : L} (h : B.Exec (cold c x) (direct c d) u i)
    (ne : d≠[]) (P : Block Packing.Wide) :
    (join B P).Exec (Front.bank (localTapes c [] (TreeIO.tape x) []) (fun _=>[]))
      (Front.bank (localTapes c [] d []) (fun _=>[])) u (i+4) :=
  Join.direct P (c:=localTapes c [] (TreeIO.tape x) []) (c':=localTapes c [] d [])
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) h ne

theorem join_solve {z : BitYBackend.Final k N} {c' : Local}
    (h : B.Exec (cold c x) (bank c' (Packing.input z x)) u i)
    (no : c' .d=[]) (p : P.Exec (Packing.initial z x) (Packing.output z) j) :
    (join B P).Exec (Front.bank (localTapes c [] (TreeIO.tape x) []) (fun _=>[]))
      (Front.bank c' (Joined.initial z)) u (i+j+3) :=
  Join.solve (c:=localTapes c [] (TreeIO.tape x) []) (c':=c') (a:=Packing.input z x)
    (x:=Joined.initial z) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) h no p

end BitTape.Bridge
#print axioms BitTape.Bridge.join_solve
