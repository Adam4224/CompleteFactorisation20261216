module

public import BitTapeRationalSearch
public import BitTapeRationalEmit

@[expose] public section

/-! Physical environment for a stream of selected row words. -/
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


inductive Port where
  | src | dst | width | modulus | sign | table | denom | mult | prime | order | key | residue | exp
  deriving DecidableEq
instance : Fintype Port := ⟨{.src,.dst,.width,.modulus,.sign,.table,.denom,.mult,.prime,.order,
  .key,.residue,.exp},by intro i;cases i <;> simp⟩

variable (F : Family N k) (B : ℕ)

def bank (D M s o p e i r a : L) : Store Port Cell
  | .width => zeros B
  | .modulus => num N.size N
  | .sign => annotation F.keyResidue B .sign
  | .table => Slot.table F B
  | .denom => D
  | .mult => M
  | .src => s
  | .dst => o
  | .prime => p
  | .order => e
  | .key => i
  | .residue => r
  | .exp => a

def mem (D M s o : L) := bank F B D M s o [] [] [] [] []
def den (j : ℕ) := annotation F.keyResidue B (.denominator j)
def times (B m : ℕ) := num B m

variable {F B}
theorem nat_length (p : ℕ) : (stream nat p).length=2*p.size+1 := by
  simp only [nat_eq,bits,List.length_map,label_size,low,digits_length]

theorem tape_append (a b : List Entry) :
    tape F.keyResidue B (a++b)=tape F.keyResidue B a++tape F.keyResidue B b :=
  List.flatMap_append

theorem cons_cost {X : Type} (c : Code X) (x : X) (xs : List X) :
    (stream (many c) (x::xs)).length=(stream c x).length+(stream (many c) xs).length+1 := by
  rw [cons_eq,List.length_cons,List.length_append]

variable {X Y : Type}

def stage (F : Family N k) (B : ℕ) (D M : L) (P : Block Port)
    (input out : L) (cost : ℕ) : Prop :=
  ∀ s o, P.Exec (mem F B D M (input++s) o) (mem F B D M s (push out o)) cost

variable {D M : L} {P : Block Port}

theorem walk (c : Code X) (f : Y → X) (out : Y → L) (cost : ℕ)
    (h : ∀ y, (stream c (f y)).length≤B →
      stage F B D M P (stream c (f y)) (out y) (((stream c (f y)).length+1)*cost))
    (ys : List Y) (fit : (stream (many c) (ys.map f)).length≤B) :
    stage F B D M (Each.block P .src) (stream (many c) (ys.map f)) (ys.flatMap out)
      ((stream (many c) (ys.map f)).length*(cost+2)) := by
  intro s o
  induction ys generalizing o with
  | nil =>
    refine Block.Exec.mono (n:=1) (Each.stop rfl ?_) ?_
    · intro i g;cases i <;> first | rfl | exact (g rfl).elim
    · change 1≤1*(cost+2)
      omega
  | cons y ys ih =>
    rw [List.map_cons,cons_cost] at fit
    have a := h y (by omega) (stream (many c) (ys.map f)++s) o
    have b := ih (by omega) (push (out y) o)
    rw [List.map_cons,cons_cost,cons_eq,List.cons_append,List.append_assoc,List.flatMap_cons,push_append]
    refine (Each.next (i:=Port.src) rfl ?_ a b).mono ?_
    · intro i g;cases i <;> first | rfl | exact (g rfl).elim
    · simp only [Nat.add_mul,Nat.mul_add,one_mul];omega

theorem stage.mono {x y : L} {a b : ℕ} (h : stage F B D M P x y a) (le : a≤b) :
    stage F B D M P x y b := fun s o=>(h s o).mono le

theorem stage.pair {x y v t : L} {Q : Block Port} {a b : ℕ}
    (h : stage F B D M P x v a) (g : stage F B D M Q y t b) :
    stage F B D M (P.seq Q) (x++y) (v++t) (a+1+b) := by
  intro s o
  rw [List.append_assoc,push_append]
  exact (h _ _).seq (g _ _)

end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.walk
