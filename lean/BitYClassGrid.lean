module

public import BitYPreRange
public import BitYPrePrimitives
public import KalaiBinaryClassCursor

@[expose] public section

/-! Traverse a row of candidate labels once. Only the selected branch
forces the tail. The accumulator already contains the later rows. -/
namespace BitYClassGrid
open BitXCode BitYCost BitYPre
open KalaiBinaryClassCursor (rectangles)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

def pairs : List (ℕ × ℕ) → T
  | [] => .nil
  | (i,j)::xs => .pair (.pair (num i) (num j)) (pairs xs)

def row (k i : ℕ) (js : List ℕ) :=
  (js.filter fun j => decide (2*i+j≤k)).map fun j => (i,j)

def scan : T :=
  let j := T.arg.fst.fst
  let i := T.arg.snd.fst
  let k := T.arg.snd.snd.fst
  let test := (leCode.app ((addCode.app ((addCode.app i).app i)).app j)).app k
  let tail := T.self.app (T.arg.fst.snd.mk T.arg.snd)
  .branch T.arg.fst T.arg.snd.snd.snd (.branch test tail ((i.mk j).mk tail))

def state (js : List ℕ) (k i : ℕ) (xs : List (ℕ × ℕ)) : T :=
  .pair (nums js) (.pair (num i) (.pair (num k) (pairs xs)))

def rowFee (k s : ℕ) := s*(220*k.size+220)+10

theorem scan_run (k i : ℕ) (hi : i≤k) (js : List ℕ) (hj : ∀ j∈js, j≤k) (xs : List (ℕ × ℕ)) (ρ : T) :
    Within scan (.pair (state js k i xs) (.pair scan ρ)) (pairs (row k i js ++ xs)) (rowFee k js.length) := by
  unfold rowFee row
  induction js with
  | nil => exact (Within.no Within.arg.left Within.arg.right.right.right).mono (by simp)
  | cons j js ih =>
    let e := T.pair (state (j::js) k i xs) (.pair scan ρ)
    have h : Within .arg e (.pair (.pair (num j) (nums js)) (.pair (num i) (.pair (num k) (pairs xs)))) 2 := .arg
    have test := le_apply (add_apply (add_apply h.right.left h.right.left) h.left.left) h.right.right.left
    rw [← two_mul] at test
    have bi := Nat.size_le_size hi
    have bj := Nat.size_le_size (hj j (by simp))
    have double := BitYArithmetic.size_mul 2 i
    rw [show Nat.size 2=2 by decide] at double
    have bound := min_le_right (2*i+j).size k.size
    have tail := Within.app Within.self (h.left.right.mk h.right) (ih (fun a h => hj a (List.mem_cons_of_mem _ h)))
    rw [List.length_cons,Nat.succ_mul js.length,List.filter_cons]
    split
    · rename_i p
      rw [p] at test
      exact (h.left.yes (test.yes ((h.right.left.mk h.left.left).mk tail))).mono (by omega)
    · rename_i p
      rw [Bool.eq_false_iff.mpr p] at test
      exact (h.left.yes (test.no tail)).mono (by omega)

def grid : T :=
  let tail := T.self.app (T.arg.fst.snd.mk T.arg.snd)
  let cur := T.arg.snd.fst.mk (T.arg.fst.fst.mk (T.arg.snd.snd.mk tail))
  .branch T.arg.fst T.nil.literal (.app scan.lam cur)

def gridFee (k s : ℕ) := s*(rowFee k (k+1)+40)+5

theorem grid_run (k : ℕ) (xs : List ℕ) (ok : ∀ i∈xs, i≤k) (ρ : T) :
    Within grid (.pair (.pair (nums xs) (.pair (nums (List.range (k+1))) (num k))) (.pair grid ρ))
      (pairs (xs.flatMap fun i=>row k i (List.range (k+1)))) (gridFee k xs.length) := by
  unfold gridFee
  induction xs with
  | nil => exact (Within.no Within.arg.left Within.literal).mono (by simp)
  | cons i xs ih =>
    let js := List.range (k+1)
    let v := T.pair (.pair (num i) (nums xs)) (.pair (nums js) (num k))
    let e := T.pair v (.pair grid ρ)
    have h : Within .arg e (.pair (.pair (num i) (nums xs)) (.pair (nums js) (num k))) 2 := .arg
    have tail := Within.app Within.self (h.left.right.mk h.right) (ih (fun a h => ok a (List.mem_cons_of_mem _ h)))
    have more := scan_run k i (ok i (by simp)) js (fun a b => Nat.le_of_lt_succ (List.mem_range.mp b))
      (xs.flatMap fun j=>row k j js) e
    have work := h.right.left.mk (h.left.left.mk (h.right.right.mk tail))
    rw [List.length_cons,Nat.succ_mul,List.flatMap_cons]
    rw [show js.length=k+1 from List.length_range] at more
    exact (h.left.yes (.app .lam work more)).mono (by omega)

def collect : T := .app grid.lam (.mk .arg (.mk .arg T.outer.fst))
def code : T := .lam (.app collect.lam (.app rangeCode (.app (.app addCode .arg) (.literal (num 1)))))
def price (k : ℕ) := rangeCost (k+1)+gridFee k (k+1)+15*k.size+160

theorem counted (k : ℕ) (ρ : T) :
    Within code.right (.pair (num k) (.pair code.right ρ)) (pairs (rectangles k)) (price k) := by
  let e := T.pair (num k) (.pair code.right ρ)
  have h : Within .arg e (num k) 2 := .arg
  have r := range_counted (add_apply h (Within.literal (y:=num 1)))
  let t := T.pair (nums (List.range (k+1))) (.pair collect e)
  have run := grid_run k (List.range (k+1)) (fun _ hi => Nat.le_of_lt_succ (List.mem_range.mp hi)) t
  rw [List.length_range] at run
  have a : Within .arg t (nums (List.range (k+1))) 2 := .arg
  have p : Within collect t (pairs (rectangles k)) _ :=
    Within.app Within.lam (a.mk (a.mk Within.outer.left)) run
  exact (Within.app .lam r p).mono (by unfold price; rw [show Nat.size 1=1 by decide]; omega)

theorem represents (xs : List (ℕ×ℕ)) : RL (RP RN RN) xs (pairs xs) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    obtain ⟨i,j⟩ := s
    exact ⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,ih⟩

theorem rule (ρ : T) :
    Realizes (Arrow RN fun _ => RL (RP RN RN)) rectangles code ρ := by
  apply Realizes.lam
  rintro k _ rfl
  exact ⟨_,(counted k ρ).value,represents _⟩

end BitYClassGrid
#print axioms BitYClassGrid.rule
