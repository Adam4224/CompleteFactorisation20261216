module

public import BitTapeTreeStep

@[expose] public section

/-! Input bank for physical preparation of a reached sparse call. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitTape.TreeIO (width tape)
open BitTape.Compact (bin)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 60000
variable {k N : ℕ}

abbrev L := List Cell
inductive Input where
  | kept | pivots | scalars | start | ctx | k | n | denoms | raw | mark
  deriving DecidableEq

instance : Fintype Input :=
  ⟨{.kept,.pivots,.scalars,.start,.ctx,.k,.n,.denoms,.raw,.mark},
    by intro i;cases i <;> simp⟩

def supply {A : Type} (kept pivots scalars start ctx k n denoms raw mark : A) : Input → A
  | .kept => kept
  | .pivots => pivots
  | .scalars => scalars
  | .start => start
  | .ctx => ctx
  | .k => k
  | .n => n
  | .denoms => denoms
  | .raw => raw
  | .mark => mark

def segment (x : T) := tape x ++ [Cell.last]
def batch {A : Type} (f : A → T) (xs : List A) := xs.flatMap fun x => segment (f x)

theorem batch_length {A : Type} (f : A → T) (xs : List A) {m : ℕ}
    (h : ∀ x ∈ xs, width (f x) ≤ m) : (batch f xs).length ≤ xs.length * (m+1) := by
  induction xs with
  | nil => simp [batch]
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [batch,List.flatMap_cons,List.length_append,segment,TreeIO.tape_len,
      List.length_nil,List.length_cons,Nat.add_mul,one_mul] at b ⊢
    omega

end BitTape.Packing
#print axioms BitTape.Packing.batch_length
