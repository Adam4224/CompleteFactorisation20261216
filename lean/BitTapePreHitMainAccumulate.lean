module

public import BitTapePreHitMainNormalize
public import BitTapeRationalBranch

@[expose] public section

/-! A field factor ends the itinerary. A failed field ends it with a
distinct marker. A regular answer updates the residue and reclaims the
product tape. All three paths leave the selected rows intact. -/
namespace BitTape.PreHit.Main.Loader
open BitTape.Order
open BitTape.Order.Height (nat)
open BitTape.Pick.Scalar (num)
open MainInternalChildLoop (Outcome)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 60000
variable {N : ℕ}

open BitTape.Rational.Branch (choose choose_yes choose_no)
open BitTape.Pick.Scalar (Port)

def signal : Block Reg := Control.one (fun _ => fun
  | .points => .push .mark
  | _ => .stay)
def discard := bank false false true false false false false false
def reject := (Sweep.program discard).seq signal

theorem reject_run (s r : L) (N : ℕ) :
    reject.Exec (ready s r N []) (plain [] r [] [.mark]) (s.length+N.size+4) := by
  have eq : Sweep.retain discard (ready s r N []) = plain [] r [] [] := by
    funext i; cases i <;> rfl
  have c := Sweep.exec discard (ready s r N []) (s.length+N.size+1) (by
    intro i h;cases i <;> first | cases h; done | simp only [ready,bank,Height.len,List.length_nil]; omega)
  rw [eq] at c
  have b : signal.Exec (plain [] r [] []) (plain [] r [] [.mark]) 1 := by
    apply Control.exec
    intro i;cases i <;> rfl
  exact (c.seq b).mono (by omega)

abbrev Wide := Reg ⊕ Bool
def pack (v : Store Reg Cell) (n a : L) : Store Wide Cell
  | .inl i => v i
  | .inr false => n
  | .inr true => a

def localPorts : Link Reg Wide where
  toSlot i := some (.inl i)
  fromSlot
    | .inl i => some i
    | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (i|i) j h <;> cases h; rfl

theorem liftLocal {P : Block Reg} {v w : Store Reg Cell} {b : ℕ} (h : P.Exec v w b) (n a : L) :
    (localPorts.subcall P).Exec (pack v n a) (pack w n a) b :=
  localPorts.subrun h (fun _ => rfl) (fun _ => rfl) (by rintro (i|i) h' <;> cases i <;> first | rfl | cases h')

def productPorts : Link Port Wide where
  toSlot
    | .acc => some (.inr true)
    | .mult => some (.inl .points)
    | .modulus => some (.inr false)
  fromSlot
    | .inr true => some .acc
    | .inr false => some .modulus
    | .inl .points => some .mult
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def accumulate := (localPorts.subcall normalize).seq (productPorts.subcall Mod.Update.block)

def finish (v : View Wide Cell) := decide (v (.inl .points)=some .mark)
def empty (v : View Wide Cell) := decide (v (.inl .points)=none)
def advance := choose finish (localPorts.subcall extractFactor)
  (choose empty (localPorts.subcall reject) accumulate)

def state (v : Store Reg Cell) (a : ZMod N) := pack v (num N.size N) (num N.size a.val)

variable [NeZero N]
theorem accumulate_run (s r : L) (a b : ZMod N) :
    accumulate.Exec (state (ready s r N (nat b.val)) a) (state (plain s r [] []) (a*b))
      (5*N.size+Mod.Update.price N.size+13) := by
  have u := liftLocal (normalize_run (ZMod.val_lt b) s r) (num N.size N) (num N.size a.val)
  have w := Mod.Update.exec (NeZero.pos N) (Nat.lt_size_self N) (ZMod.val_lt a) (ZMod.val_lt b)
  rw [← ZMod.val_mul] at w
  have d : (productPorts.subcall Mod.Update.block).Exec
      (state (plain s r [] (num N.size b.val)) a) (state (plain s r [] []) (a*b))
      (Mod.Update.price N.size) := by
    apply productPorts.subrun w
    · intro i;cases i <;> rfl
    · intro i;cases i <;> rfl
    · rintro (i|i) h; cases i <;> first | rfl | cases h
      cases i <;> cases h
  exact (u.seq d).mono (by omega)

def updated (s r : L) (a : ZMod N) : Outcome N (ZMod N) → Store Wide Cell
  | .row b => state (plain s r [] []) (a*b)
  | .factor d _ => state (plain [] r [] (num N.size d)) a
  | .failed => state (plain [] r [] [.mark]) a

theorem advance_run (s r : L) (a : ZMod N) (y : Outcome N (ZMod N)) :
    advance.Exec (state (ready s r N (Answer.result y)) a) (updated s r a y)
      (s.length+5*N.size+Mod.Update.price N.size+19) := by
  let m := num N.size N
  let z := num N.size a.val
  cases y with
  | failed =>
    have d := liftLocal (reject_run s r N) m z
    have t := choose_yes (cond:=empty) (D:=accumulate) rfl d
    exact (choose_no (cond:=finish) (P:=localPorts.subcall extractFactor) rfl t).mono (by omega)
  | factor d h =>
    have t := liftLocal (extractFactor_run h.2.1 s r) m z
    exact (choose_yes (cond:=finish) (D:=choose empty (localPorts.subcall reject) accumulate)
      rfl t).mono (by omega)
  | row b =>
    have c : empty (peek (state (ready s r N (nat b.val)) a)) = false := by rw [signed];rfl
    have e : finish (peek (state (ready s r N (nat b.val)) a)) = false := by rw [signed];rfl
    have d := choose_no (P:=localPorts.subcall reject) c (accumulate_run s r a b)
    exact (choose_no (P:=localPorts.subcall extractFactor) e d).mono (by omega)

end BitTape.PreHit.Main.Loader
#print axioms BitTape.PreHit.Main.Loader.advance_run
