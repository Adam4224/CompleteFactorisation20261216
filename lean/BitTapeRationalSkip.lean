module

public import BitTapeRationalWalk

@[expose] public section

namespace BitTape.Rational.Build
open BitTape.Reduce (L)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
open NativeMixedLedger (FieldSlot slotID Family Archive)
open Pick.Content (Code item together seq many nat coords factors atoms line bundle summary coordinates)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
variable {N w k B j m p : ℕ}


namespace Skip

inductive Q where
  | take | pass | done
  deriving DecidableEq
instance : Fintype Q := ⟨{.take,.pass,.done},by intro i;cases i <;> simp⟩

def rule : Rule Unit Cell Q
  | .take,h => (if h () = some (.bit true) then .pass else .done, fun _ => .pop)
  | .pass,_ => (.take,fun _ => .pop)
  | .done,_ => (.done,fun _ => .stay)
theorem stopped : Stopped rule .done := fun _=>rfl

theorem run (x : List Bool) (s : L) :
    Runs rule .take (fun _=>bits (label x)++s) .done (fun _=>s) (2*x.length+1) := by
  induction x with
  | nil => exact .one rfl (by intro i;cases i;rfl)
  | cons b x ih =>
    have t : Runs rule .take (fun _=>bits (label (b::x))++s) .pass
        (fun _=>.bit b::(bits (label x)++s)) 1 := .one rfl (by intro i;cases i;rfl)
    exact (t.trans ((Runs.one rfl (by intro i;cases i;rfl)).trans ih)).mono (by rw [List.length_cons];omega)

def link : Link Unit Port where
  toSlot _ := some .src
  fromSlot | .src => some () | _ => none
  forward := by intro i j h;cases i;cases h;rfl
  backward := by intro j i h;cases j <;> cases h; rfl

def one := link.call rule .take .done stopped
def pair := one.seq one
def manyPairs := Each.block pair .src

variable {F : Family N k} {D M : L}

theorem one_exec (n : ℕ) :
    stage F B D M one (stream nat n) [] (stream nat n).length := by
  intro s o
  rw [nat_length,nat_eq]
  have h := run (low n n.size) s
  rw [show (low n n.size).length=n.size by simp [low]] at h
  exact link.invoke stopped h (by intro i;cases i;rfl) (by intro i;cases i;rfl)
    (by intro i g;cases i <;> first | rfl | cases g)

theorem pair_exec (p : ℕ × ℕ) :
    stage F B D M pair (stream coords p) [] (((stream coords p).length+1)*1) := by
  rcases p with ⟨x,y⟩
  rw [coords,pair_eq,List.length_append]
  exact ((one_exec x).pair (one_exec y)).mono (by omega)

theorem many_exec (ps : List (ℕ × ℕ)) (fit : (stream factors ps).length≤B) :
    stage F B D M manyPairs (stream factors ps) [] ((stream factors ps).length*3) := by
  have h := walk (F:=F) (D:=D) (M:=M) (P:=pair) (B:=B) coords id (fun _=>[]) 1
    (fun x _=>pair_exec x) ps (by rw [List.map_id];exact fit)
  have nil : ps.flatMap (fun _=> ([] : L))=[] := by
    clear fit h
    induction ps <;> simp [*]
  rw [List.map_id,nil] at h
  exact h

end Skip
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Skip.many_exec
