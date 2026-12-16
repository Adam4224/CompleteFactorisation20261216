module

public import BitTapeArenaAct

@[expose] public section

namespace BitTape.Arena
open BitXHeap (Program Op Valid logical applyAct)
variable {r l N : ℕ} {s : BitXHeap.State r l} {P : Program r l}
set_option maxHeartbeats 2500000

inductive Hop (P : Program r l) :
    Option (Fin l) → Store (Stack r) Cell → Option (Fin l) → Store (Stack r) Cell → List Bool → ℕ → Prop where
  | jump {q : Fin l} {op : Op r l} (e : P.code q=op)
    {m t u : Store (Stack r) Cell} {k : ℕ} {v : Option (Fin l)} {bs : List Bool}
    (b : Bool) (h : (code op).Exec m t k)
    (next : ((branch op (peek t)).2 b).1=v)
    (bits : (if (branch op (peek t)).1 then [b] else [])=bs)
    (heads : ∀ i, (((branch op (peek t)).2 b).2 i).act (t i)=u i) :
    Hop P (some q) m v u bs (k+1)

open Hop
theorem Hop.path {q v : Option (Fin l)} {m u : Store (Stack r) Cell} {bs : List Bool} {n : ℕ}
    (g : Hop P q m v u bs n) : (flow P).Path q m v u bs n := by
  rcases g with @⟨q,op,e,m,t,u,k,v,bs,b,h,next,bits,heads⟩
  have codeEq : (flow P).code q=code op := congrArg code e
  have branchEq : (flow P).branch q=branch op := congrArg branch e
  apply (flow P).jump (q:=q) (y:=t) b (codeEq.symm ▸ h)
  · rw [branchEq]
    cases op <;> exact next
  · rw [branchEq]; exact bits
  · rw [branchEq]
    cases op <;> exact heads

def tick (t : ℕ) := price t+1

theorem go_act (v : Valid s N) (o : List Bool) {a : BitXHeap.Act r} {j : Fin l}
    (e : P.code s.pc=.act a j) :
    Hop P (some s.pc) (bank s o) (some j)
      (bank (applyAct logical {s with pc:=j} a) (recordOut s o a)) [] (tick s.top) := by
  apply Hop.jump e false (act_exec v o a) rfl rfl
  intro k
  cases a <;> rfl

theorem go_test (s : BitXHeap.State r l) (o : List Bool) {i : Fin r} {z y : Fin l}
    (e : P.code s.pc=.test i z y) :
    Hop P (some s.pc) (bank s o) (some (if s.bits i then y else z))
      (bank s o) [] (tick s.top) := by
  have a := (nop_exec (bank s o)).mono (show 1≤price s.top from le_trans (by decide) (price_min _))
  apply Hop.jump e false a _ rfl (fun _ => rfl)
  change some (if (tally (s.bits i).toNat).head?.isSome then y else z)=_
  rw [isBit]

theorem go_equal (v : Valid s N) (o : List Bool) {i j : Fin r} {z y : Fin l}
    (e : P.code s.pc=.equal i j z y) :
    Hop P (some s.pc) (bank s o) (some (if logical.eq (s.ptr i) (s.ptr j) then y else z))
      (bank s o) [] (tick s.top) := by
  apply Hop.jump e false (Equal.exec v o i j) _ rfl
  · intro k
    change (onlyAt .flag .pop k).act (changeAt _ _ _ k)=_
    by_cases h : k=.flag
    · subst k; rw [changed]; cases decide (s.ptr i=s.ptr j) <;> rfl
    · rw [other _ h]; simp [onlyAt,h,Cmd.act]
  · change some (if (changeAt _ .flag _ .flag).head?.isSome then y else z)=_
    rw [changed,isBit]; rfl

def drawn (s : BitXHeap.State r l) (i : Fin r) (j : Fin l) (b : Bool) :=
  {s with bits:=Function.update s.bits i b,pc:=j}

theorem go_draw (s : BitXHeap.State r l) (o : List Bool) {i : Fin r} {j : Fin l}
    (e : P.code s.pc=.draw i j) (b : Bool) :
    Hop P (some s.pc) (bank s o) (some j) (bank (drawn s i j b) o) [b] (tick s.top) := by
  have a := (clean (m:=bank s o) (i:=.bit i) (x:=tally (s.bits i).toNat) rfl).mono
    (show _≤price s.top by rw [length_tally]; have := bit_le (s.bits i); have := price_min s.top; omega)
  change Hop P _ _ _ (bank {s with bits:=Function.update s.bits i b} o) _ _
  rw [bit_change]
  apply Hop.jump e b a rfl rfl
  intro k
  change (onlyAt (.bit i) (putBit b) k).act (changeAt _ _ _ k)=_
  by_cases h : k=.bit i
  · subst k; rw [changed,changed]; simpa [onlyAt] using putBit_act b
  · rw [other _ h,other _ h]; simp [onlyAt,h,Cmd.act]

def stoppedBank (s : BitXHeap.State r l) (o : List Bool) (answer : Bool) :=
  changeAt (bank s o) (if answer then .status else .flag) [.bit answer]

theorem go_halt (s : BitXHeap.State r l) (o : List Bool) (b : Bool)
    (e : P.code s.pc=if b then .answer else .fail) :
    Hop P (some s.pc) (bank s o) none (stoppedBank s o b) [] 2 := by
  cases b <;> apply Hop.jump e false (nop_exec (bank s o)) rfl rfl <;> intro k <;> cases k <;> rfl

end BitTape.Arena
#print axioms BitTape.Arena.go_draw
