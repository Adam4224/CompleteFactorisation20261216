module

public import BitXHeapPair

@[expose] public section

/-! A bounded unary tag test shared by evaluation and continuation return.
The tables are proof-side names for the actual labels of `core`. -/
namespace BitXHeap.Tree
open BitXCode
set_option autoImplicit false

variable {l : ℕ} {P : Program 32 l} {pc : Label → Fin l} {done : Fin l}

def testAt : Bool → ℕ → Label
  | false, i => ⟨(8+2*i)%128,Nat.mod_lt _ (by decide)⟩
  | true, 7 => 93
  | true, i => ⟨(56+2*i)%128,Nat.mod_lt _ (by decide)⟩

def nextAt : Bool → ℕ → Label
  | _, 7 => 92
  | false, i => ⟨(9+2*i)%128,Nat.mod_lt _ (by decide)⟩
  | true, i => ⟨(57+2*i)%128,Nat.mod_lt _ (by decide)⟩

def dest : Bool → ℕ → Label
  | false, 0 => 23
  | false, 1 => 24
  | false, 2 | false, 3 => 25
  | false, 4 | false, 5 | false, 7 => 27
  | false, 6 => 33
  | true, 1 => 70
  | true, 2 => 74
  | true, 3 => 75
  | true, 4 => 76
  | true, 5 => 82
  | true, 6 => 87
  | true, 7 => 78
  | _,_ => 92

theorem test_code (h : Loaded P pc done) (b : Bool) (i : ℕ) (hi : i ≤ 7) :
    P.code (pc (testAt b i)) = .equal 8 14 (pc (nextAt b i)) (pc (dest b i)) := by
  rw [h]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem next_code (h : Loaded P pc done) (b : Bool) (i : ℕ) (hi : i < 7) :
    P.code (pc (nextAt b i)) = .act (.follow 8 8 true) (pc (testAt b (i+1))) := by
  rw [h]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem set_same (a : Vars) (i : R) (x : T) (e : a i = x) : set a i x = a := by
  funext j
  by_cases hj : j = i <;> simp [set,hj,e]

theorem set_set (a : Vars) (i : R) (x y : T) : set (set a i x) i y = set a i y := by
  funext j
  by_cases hj : j = i <;> simp [set,hj]

theorem decode (h : Loaded P pc done) (b : Bool) (i n : ℕ) (hi : i+n ≤ 7)
    (a : Vars) (e : a .tmp = .tag n) :
    Runs P (2*n+1) (pc (testAt b i)) a (pc (dest b (i+n))) (set a .tmp .nil) := by
  induction n generalizing i a with
  | zero =>
    rw [set_same a _ .nil e]
    exact Runs.test a .tmp (test_code h b i hi) e
  | succ n ih =>
    have no := Runs.nonempty a .tmp (test_code h b i (by omega)) (by rw [e,T.tag]; simp)
    have shift := Runs.follow a .tmp .tmp true (next_code h b i (by omega))
    have tail := ih (i+1) (by omega) _ (show
        set a .tmp (side (a .tmp) true) .tmp = T.tag n by simp [set,side,e,T.tag,T.right])
    have run := (no.trans shift).trans tail
    rw [set_set,show i+1+n = i+n.succ by omega] at run
    exact run.weaken (by omega)

def readOp (a : Vars) (n : ℕ) (x : T) : Vars :=
  set (set (set a .tag (.tag n)) .data x) .tmp .nil

def frame (n : ℕ) (payload k : T) : T := .pair (.pair (.tag n) payload) k

theorem dispatch_eval (h : Loaded P pc done) (a : Vars) {n : ℕ} {x : T}
    (e : a .code = .pair (.tag n) x) (hn : n ≤ 7) :
    Runs P 18 (pc 5) a (pc (dest false n)) (readOp a n x) := by
  have one := Runs.follow a .tag .code false (j := pc 6) (h 5)
  have two := one.trans (Runs.follow _ .data .code true (j := pc 7) (h 6))
  have three := two.trans (Runs.move _ .tmp .tag (j := pc 8) (h 7))
  simp only [side,Bool.false_eq_true,ite_false,ite_true,e,T.left,T.right,
    show ∀ (x : Vars) (y : T), set x .tag y .code = x .code from fun _ _ => rfl,
    show ∀ (x : Vars) (y : T), set x .data y .tag = x .tag from fun _ _ => rfl,
    show ∀ (x : Vars) (y : T), set x .tag y .tag = y from fun _ _ => rfl] at three
  have jump := decode h false 0 n (by omega)
    (set (set (set a .tag (.tag n)) .data x) .tmp (.tag n)) rfl
  rw [Nat.zero_add,set_set] at jump
  exact (three.trans jump).weaken (by omega)

theorem dispatch_return (h : Loaded P pc done) (a : Vars) {n : ℕ} {x k : T}
    (e : a .stack = frame n x k) (hn : n ≤ 7) :
    Runs P 21 (pc 50) a (pc (dest true n)) (readOp (set a .stack k) n x) := by
  have r₁ := Runs.nonempty a .stack (j := pc 51) (k := done) (h 50) (by rw [e]; simp [frame])
  have r₂ := r₁.trans (Runs.follow _ .tmp .stack false (j := pc 52) (h 51))
  have r₃ := r₂.trans (Runs.follow _ .stack .stack true (j := pc 53) (h 52))
  have r₄ := r₃.trans (Runs.follow _ .tag .tmp false (j := pc 54) (h 53))
  have r₅ := r₄.trans (Runs.follow _ .data .tmp true (j := pc 55) (h 54))
  have r₆ := r₅.trans (Runs.move _ .tmp .tag (j := pc 56) (h 55))
  let t := set (set (set (set (set a .tmp (.pair (.tag n) x)) .stack k)
    .tag (.tag n)) .data x) .tmp (.tag n)
  have start : Runs P 6 (pc 50) a (pc 56) t := by
    simpa [t,set,side,e,frame,T.left,T.right] using r₆
  have jump := decode h true 0 n (by omega) t rfl
  have out : set t .tmp .nil = readOp (set a .stack k) n x := by
    funext i; cases i <;> rfl
  rw [Nat.zero_add,out] at jump
  exact (start.trans jump).weaken (by omega)

end BitXHeap.Tree
