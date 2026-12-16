module

public import BitXHeapDecode

@[expose] public section

/-! Constructor-level paths through the fixed evaluator. No instruction
uses an expression size, stack depth or counter supplied by the proof. -/
namespace BitXHeap.Tree
open BitXCode
set_option autoImplicit false

variable {l : ℕ} {P : Program 32 l} {pc : Label → Fin l} {done : Fin l}

def pushed (a : Vars) : Vars :=
  let f := T.pair (a .tag) (a .data)
  set (set a .data f) .stack (.pair f (a .stack))

theorem push (h : Loaded P pc done) (a : Vars) :
    Runs P 8 (pc 40) a (pc 5) (pushed a) := by
  have one := Runs.pair a .data .tag .data (j := pc 41) (k := pc 42) (p := pc 43) (q := pc 44)
    (h 40) (h 41) (h 42) (h 43)
  exact one.trans (Runs.pair _ .stack .data .stack (j := pc 45) (k := pc 46) (p := pc 47)
    (q := pc 5) (h 44) (h 45) (h 46) (h 47))

theorem project_enter (h : Loaded P pc done) (a : Vars) {n : ℕ} {e : T}
    (op : a .code = .pair (.tag n) e) (hn : n = 2 ∨ n = 3) :
    ∃ b, Runs P 28 (pc 5) a (pc 5) b ∧ b .code = e ∧ b .env = a .env ∧
      b .stack = frame n .nil (a .stack) := by
  have d := dispatch_eval h a op (by omega)
  rw [show dest false n = 25 by rcases hn with rfl|rfl <;> rfl] at d
  have m := d.trans (Runs.move _ .code .data (j := pc 26) (h 25))
  have c := m.trans (Runs.clear _ .data (j := pc 40) (h 26))
  exact ⟨_,c.trans (push h _),rfl,rfl,rfl⟩

theorem project_return (h : Loaded P pc done) (a : Vars) {k : T} (side : Bool)
    (stack : a .stack = frame (if side then 3 else 2) .nil k) :
    ∃ b, Runs P 22 (pc 50) a (pc 50) b ∧ b .res = Tree.side (a .res) side ∧ b .stack = k := by
  have d := dispatch_return h a stack (by split <;> decide)
  cases side
  · exact ⟨_,d.trans (Runs.follow _ .res .res false (j := pc 50) (h 74)),rfl,rfl⟩
  · exact ⟨_,d.trans (Runs.follow _ .res .res true (j := pc 50) (h 75)),rfl,rfl⟩

theorem first_enter (h : Loaded P pc done) (a : Vars) {n : ℕ} {e f : T}
    (op : a .code = .pair (.tag n) (.pair e f)) (hn : n = 4 ∨ n = 5 ∨ n = 7) :
    ∃ b, Runs P 32 (pc 5) a (pc 5) b ∧ b .code = e ∧ b .env = a .env ∧
      b .stack = frame n (.pair f (a .env)) (a .stack) := by
  have d := dispatch_eval h a op (by omega)
  rw [show dest false n = 27 by rcases hn with rfl|rfl|rfl <;> rfl] at d
  have left := d.trans (Runs.follow _ .code .data false (j := pc 28) (h 27))
  have right := left.trans (Runs.follow _ .data .data true (j := pc 29) (h 28))
  have saved := right.trans (Runs.pair _ .data .data .env (j := pc 30) (k := pc 31)
    (p := pc 32) (q := pc 40) (h 29) (h 30) (h 31) (h 32))
  exact ⟨_,saved.trans (push h _),rfl,rfl,rfl⟩

theorem second_tag (h : Loaded P pc done) (a : Vars) {n m : ℕ} {t k : T}
    (stack : a .stack = frame n t k) (hn : (n = 4 ∧ m = 1) ∨ (n = 7 ∧ m = 6)) :
    ∃ b, Runs P 24 (pc 50) a (pc 79) b ∧ b .data = t ∧ b .tag = .tag m ∧
      b .res = a .res ∧ b .stack = k := by
  have d := dispatch_return h a stack (by omega)
  rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have x := d.trans (Runs.follow _ .tag .tag true (j := pc 77) (h 76))
    have y := x.trans (Runs.follow _ .tag .tag true (j := pc 78) (h 77))
    have z := y.trans (Runs.follow _ .tag .tag true (j := pc 79) (h 78))
    exact ⟨_,z,rfl,rfl,rfl,rfl⟩
  · have x := d.trans (Runs.follow _ .tag .tag true (j := pc 79) (h 78))
    exact ⟨_,x.weaken (by decide),rfl,rfl,rfl,rfl⟩

theorem second_enter (h : Loaded P pc done) (a : Vars) {n m : ℕ} {e x k : T}
    (stack : a .stack = frame n (.pair e x) k) (hn : (n = 4 ∧ m = 1) ∨ (n = 7 ∧ m = 6)) :
    ∃ b, Runs P 35 (pc 50) a (pc 5) b ∧ b .code = e ∧ b .env = x ∧
      b .stack = frame m (a .res) k := by
  obtain ⟨t,d,hd,ht,hr,hk⟩ := second_tag h a stack hn
  have x := d.trans (Runs.follow _ .code .data false (j := pc 80) (h 79))
  have y := x.trans (Runs.follow _ .env .data true (j := pc 81) (h 80))
  have z := y.trans (Runs.move _ .data .res (j := pc 40) (h 81))
  refine ⟨_,z.trans (push h _),?_,?_,?_⟩
  · change side (t .data) false = _
    rw [hd]; rfl
  · change side (t .data) true = _
    rw [hd]; rfl
  · change T.pair (.pair (t .tag) (t .res)) (t .stack) = _
    rw [ht,hr,hk]; rfl

theorem pair_return (h : Loaded P pc done) (a : Vars) {x k : T}
    (stack : a .stack = frame 1 x k) :
    ∃ b, Runs P 25 (pc 50) a (pc 50) b ∧ b .res = .pair x (a .res) ∧ b .stack = k := by
  have d := dispatch_return h a stack (by decide)
  have z := d.trans (Runs.pair _ .res .data .res (j := pc 71) (k := pc 72)
    (p := pc 73) (q := pc 50) (h 70) (h 71) (h 72) (h 73))
  exact ⟨_,z,rfl,rfl⟩

theorem apply_enter (h : Loaded P pc done) (a : Vars) {e x k : T}
    (stack : a .stack = frame 6 (.pair e x) k) :
    ∃ b, Runs P 26 (pc 50) a (pc 5) b ∧ b .code = e ∧
      b .env = .pair (a .res) (.pair e x) ∧ b .stack = k := by
  have d := dispatch_return h a stack (by decide)
  have body := d.trans (Runs.follow _ .code .data false (j := pc 88) (h 87))
  have z := body.trans (Runs.pair _ .env .res .data (j := pc 89) (k := pc 90)
    (p := pc 91) (q := pc 5) (h 88) (h 89) (h 90) (h 91))
  exact ⟨_,z,rfl,rfl,rfl⟩

theorem branch_enter (h : Loaded P pc done) (a : Vars) {n y x k : T}
    (stack : a .stack = frame 5 (.pair (.pair n y) x) k) (b : Bool)
    (choose : (b = false ↔ a .res = .nil)) :
    ∃ u, Runs P 25 (pc 50) a (pc 5) u ∧ u .code = (if b then y else n) ∧
      u .env = x ∧ u .stack = k := by
  have d := dispatch_return h a stack (by decide)
  have load := d.trans (Runs.follow _ .env .data true (j := pc 83) (h 82))
  have cond := load.trans (Runs.follow _ .data .data false (j := pc 84) (h 83))
  cases b
  · have z := cond.trans (Runs.test _ .res (j := pc 86) (k := pc 85) (h 84) (choose.mp rfl))
    exact ⟨_,z.trans (Runs.follow _ .code .data false (j := pc 5) (h 85)),rfl,rfl,rfl⟩
  · have z := cond.trans (Runs.nonempty _ .res (j := pc 86) (k := pc 85) (h 84)
      (mt choose.mpr (by decide)))
    exact ⟨_,z.trans (Runs.follow _ .code .data true (j := pc 5) (h 86)),rfl,rfl,rfl⟩

end BitXHeap.Tree
