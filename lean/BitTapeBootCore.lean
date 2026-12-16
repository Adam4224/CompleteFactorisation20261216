module

public import BitTapeArena

@[expose] public section

/-! Record streams of the two linked input words. Each bit becomes one
node. Nonempty tails have pointer equal to the previous top. A last node
always links to zero, even for the second word. -/
namespace BitTape.Boot
open Arena (L Slot value tally record table)
open BitXHeap (Word Program Node Heap boot install logical)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

inductive Stack where
  | x | y | number | index | top | tag | left | right
  deriving DecidableEq
instance : Fintype Stack :=
  ⟨{.x,.y,.number,.index,.top,.tag,.left,.right},by intro i; cases i <;> simp⟩

def setup (x y num idx top tag left right : L) : Store Stack Cell
  | .x => x
  | .y => y
  | .number => num
  | .index => idx
  | .top => top
  | .tag => tag
  | .left => left
  | .right => right

def price (n m : ℕ) := 12*(n+m+1)^2

abbrev Columns := Slot → L
def tables (m : Heap) (t : ℕ) : Columns := fun f => table (fun i => value f (m i)) t

def result {r l : ℕ} (s : BitXHeap.State r l) (a b : Fin r) :=
  setup (bits s.input) [] (tally (s.ptr a)) (tally (s.ptr b)) (tally s.top)
    (tables s.mem s.top .tag) (tables s.mem s.top .left) (tables s.mem s.top .right)

def root (t : ℕ) (xs : Word) := if xs.isEmpty then 0 else t+xs.length
def node (b : Bool) (p : ℕ) : Node ℕ := ⟨b,fun side => if side then 0 else p⟩
def push (z : Columns) (b : Bool) (p : ℕ) : Columns :=
  fun f => record (value f (node b p)) ++ z f
def rows (t : ℕ) : Word → Columns → Columns
  | [],z => z
  | b::xs,z => rows t xs (push z b (root t xs))

theorem root_inst (t : ℕ) (m : Heap) (xs : Word) :
    (install logical m t xs).1 = root t xs ∧
      (install logical m t xs).2.1=t+xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    simp only [install,ih.2,root,List.isEmpty_cons,List.length_cons,Bool.false_eq_true,ite_false]
    exact ⟨rfl,rfl⟩

theorem table_push (m : Heap) (t : ℕ) (v : Node ℕ) (f : Slot) :
    tables (Function.update m (t+1) v) (t+1) f =
      tables m t f ++ record (value f v) := by
  unfold tables table
  rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [Function.update_self]
  apply congrArg (fun z => z ++ record (value f v))
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  rw [Function.update_of_ne (List.mem_range.mp hi).ne]

theorem tables_inst (m : Heap) (t : ℕ) (xs : Word) (z : Columns) (f : Slot) :
    let y := install logical m t xs
    tables y.2.2 y.2.1 f ++ z f = tables m t f ++ rows t xs z f := by
  induction xs generalizing z with
  | nil => rfl
  | cons b xs ih =>
    let v := node b (root t xs)
    let a := install logical m t xs
    have eq : (install logical m t (b::xs)).2.2 = Function.update a.2.2 (a.2.1+1) v := by
      rw [install]
      dsimp only
      rw [(root_inst t m xs).1]
      rfl
    dsimp only
    rw [eq]
    change tables _ (a.2.1+1) f ++ _ = _
    rw [table_push,List.append_assoc]
    exact ih (push z b (root t xs))

def empty : Columns := fun _ => []
def zero (z : Columns) : Columns := fun f => .last :: z f

theorem table_boot {r l : ℕ} (P : Program r l) (x y : Word) :
    let s := boot logical (fun _ => logical.empty) P x y
    tables s.mem s.top = zero (rows 0 x (rows x.length y empty)) := by
  let m := logical.save (fun _ => logical.empty) 0 logical.empty
  let a := install logical m 0 x
  let b := install logical a.2.2 a.2.1 y
  funext f
  change tables b.2.2 b.2.1 f = _
  have u := tables_inst a.2.2 a.2.1 y empty f
  have ht : a.2.1=x.length := (root_inst 0 m x).2.trans (Nat.zero_add _)
  have v := tables_inst m 0 x (rows a.2.1 y empty) f
  change tables b.2.2 b.2.1 f ++ [] = _ at u
  rw [List.append_nil] at u
  rw [u,v,ht]
  cases f <;> rfl

theorem result_boot {r l : ℕ} (P : Program r l) (x y : Word) :
    let s := boot logical (fun _ => logical.empty) P x y
    let z := zero (rows 0 x (rows x.length y empty))
    result s P.number P.index = setup (bits x) [] (tally x.length)
      (tally (root x.length y)) (tally (x.length+y.length)) (z .tag) (z .left) (z .right) := by
  let m := logical.save (fun _ => logical.empty) 0 logical.empty
  let a := install logical m 0 x
  have ax : a.1=x.length := by
    rw [show a.1=root 0 x from (root_inst 0 m x).1]
    cases x <;> simp [root]
  have ht : a.2.1=x.length := (root_inst 0 m x).2.trans (Nat.zero_add _)
  let b := install logical a.2.2 a.2.1 y
  have by₁ : b.1=root x.length y := by rw [show b.1=root a.2.1 y from (root_inst _ _ _).1,ht]
  have by₂ : b.2.1=x.length+y.length := by rw [show b.2.1=a.2.1+y.length from (root_inst _ _ _).2,ht]
  dsimp only [result]
  rw [table_boot]
  simp only [boot,ite_true,ite_eq_right P.distinct.symm]
  change setup (bits x) [] (tally a.1) (tally b.1) (tally b.2.1) _ _ _ = _
  rw [ax,by₁,by₂]

end BitTape.Boot
#print axioms BitTape.Boot.result_boot
