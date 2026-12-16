module

public import BitTapeArena

@[expose] public section

/-! A binary word can be expanded in time linear in its width plus
its value, including arbitrary padding at the high end. -/
namespace BitTape.Expand
open Arena (L tally)
open BitXHeap (Word value encode value_encode encode_length)

inductive PC
  | scan | read | twice | again | restore | done
  deriving DecidableEq
instance : Fintype PC :=
  ⟨{.scan,.read,.twice,.again,.restore,.done},by intro i; cases i <;> simp⟩

abbrev Stack := Bool ⊕ Bool

def setup (x y : L) : Store Bool Cell := fun i => if i then y else x
def st (x : L) (n : ℕ) (u : L) (a : ℕ) : Store Stack Cell :=
  Sum.elim (setup x (tally n)) (setup u (tally a))

def cmd (x y u v : Cmd Cell) : Stack → Cmd Cell :=
  Sum.elim (fun b => if b then y else x) (fun b => if b then v else u)
def idle : Stack → Cmd Cell := fun _ => .stay

def rule : Rule Stack Cell PC
  | .scan,v =>
    match v (.inl false) with
    | some c => (.scan,cmd .pop .stay (.push c) .stay)
    | none => (.read,idle)
  | .read,v =>
    match v (.inr false) with
    | some (.bit b) => (.twice,cmd (.push (.bit b)) .stay .pop (if b then .push .mark else .stay))
    | _ => (.done,idle)
  | .twice,v => if (v (.inl true)).isSome then
      (.again,cmd .stay .pop .stay (.push .mark))
    else (.restore,idle)
  | .again,_ => (.twice,cmd .stay .stay .stay (.push .mark))
  | .restore,v => if (v (.inr true)).isSome then
      (.restore,cmd .stay (.push .mark) .stay .pop)
    else (.read,idle)
  | .done,_ => (.done,idle)

def block : Block Bool where
  Aux := Bool
  PC := PC
  rule := rule
  start := .scan
  done := .done
  stopped := fun _ => rfl

abbrev Run := Runs rule
def price (k n : ℕ) := 5*(k+n+1)

theorem scan (x u : L) :
    Run .scan (st x 0 u 0) .read (st [] 0 (x.reverse++u) 0) (x.length+1) := by
  induction x generalizing u with
  | nil => exact .one rfl (by rintro (j|j) <;> cases j <;> rfl)
  | cons b x ih =>
    have h : Run .scan (st (b::x) 0 u 0) .scan (st x 0 (b::u) 0) 1 :=
      .one rfl (by rintro (j|j) <;> cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (b::u))).mono (by omega)

theorem twice (x u : L) (n a : ℕ) :
    Run .twice (st x n u a) .restore (st x 0 u (2*n+a)) (2*n+1) := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add]
    exact .one rfl (by rintro (j|j) <;> cases j <;> rfl)
  | succ n ih =>
    have h : Run .twice (st x (n+1) u a) .again (st x n u (a+1)) 1 :=
      .one rfl (by rintro (j|j) <;> cases j <;> rfl)
    have g : Run .again (st x n u (a+1)) .twice (st x n u (a+2)) 1 :=
      .one rfl (by rintro (j|j) <;> cases j <;> rfl)
    rw [show 2*(n+1)+a=2*n+(a+2) by omega]
    exact ((h.trans g).trans (ih (a+2))).mono (by omega)

theorem restore (x u : L) (n a : ℕ) :
    Run .restore (st x n u a) .read (st x (n+a) u 0) (a+1) := by
  induction a generalizing n with
  | zero => exact .one rfl (by rintro (j|j) <;> cases j <;> rfl)
  | succ a ih =>
    have h : Run .restore (st x n u (a+1)) .restore (st x (n+1) u a) 1 :=
      .one rfl (by rintro (j|j) <;> cases j <;> rfl)
    rw [show n+(a+1)=n+1+a by omega]
    exact (h.trans (ih (n+1))).mono (by omega)

theorem expand (x : Word) (u : L) :
    Run .read (st [] 0 ((bits x).reverse++u) 0) .read (st (bits x) (value x) u 0)
      (3*x.length+4*value x) := by
  induction x generalizing u with
  | nil => exact .refl _ _
  | cons b x ih =>
    have h : Run .read (st (bits x) (value x) (.bit b::u) 0)
        .twice (st (bits (b::x)) (value x) u b.toNat) 1 :=
      .one rfl (by rintro (j|j) <;> cases j <;> cases b <;> rfl)
    have g := twice (bits (b::x)) u (value x) b.toNat
    have r := restore (bits (b::x)) u 0 (2*value x+b.toNat)
    rw [Nat.zero_add] at r
    rw [show bits (b::x)=.bit b::bits x by rfl,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons,value]
    exact ((((ih (.bit b::u)).trans h).trans g).trans r).mono (by omega)

theorem word (x : Word) :
    block.Exec (setup (bits x) []) (setup (bits x) (tally (value x)))
      (price x.length (value x)) := by
  have h := scan (bits x) []
  have e := expand x []
  have d : Run .read (st (bits x) (value x) [] 0) .done (st (bits x) (value x) [] 0) 1 :=
    .one rfl (by rintro (j|j) <;> cases j <;> rfl)
  have a : Block.fill Bool (setup (bits x) []) = st (bits x) 0 [] 0 := by
    funext i;rcases i with j|j <;> cases j <;> rfl
  have b : Block.fill Bool (setup (bits x) (tally (value x))) = st (bits x) (value x) [] 0 := by
    funext i;rcases i with j|j <;> cases j <;> rfl
  change Run .scan (Block.fill Bool _) .done (Block.fill Bool _) _
  rw [a,b]
  exact ((h.trans e).trans d).mono (by simp only [price,bits,List.length_map];omega)

theorem exec {k n : ℕ} (fit : n<2^k) :
    block.Exec (setup (bits (encode k n)) []) (setup (bits (encode k n)) (tally n)) (price k n) := by
  simpa only [encode_length,value_encode fit] using word (encode k n)

theorem paid {k n : ℕ} (fit : n<2^k) :
    block.Paid (setup (bits (encode k n)) []) (setup (bits (encode k n)) (tally n))
      (2*price k n) := (exec fit).paid

end BitTape.Expand
#print axioms BitTape.Expand.paid
