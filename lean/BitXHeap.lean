module

public import BitXHeapVerify
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
A finite register/heap language for X. `Prog`-dependent constants, including
all label tests, are finite control. The abstract heap has consecutive node
numbers. A concrete realization will instantiate the same control with bit
strings, bit-cell RAM and a binary output counter. The machine cannot inspect
the numerical value of a handle. Only `fresh` asks the allocator for a new one.
-/
namespace BitXHeap
open BitEpochCostCutoff
set_option autoImplicit false

structure Node (H : Type) where
  bit : Bool
  link : Bool → H

/-- One nonterminal deterministic action, besides advancing the label. -/
inductive Act (r : ℕ) where
  | skip
  | set (dst : Fin r) (b : Bool)
  | copy (dst src : Fin r)
  | move (dst src : Fin r)
  | clear (dst : Fin r)
  | fresh (dst : Fin r)
  | peek (dst ptr : Fin r)
  | poke (ptr src : Fin r)
  | follow (dst ptr : Fin r) (side : Bool)
  | link (ptr src : Fin r) (side : Bool)
  | emit (src : Fin r)

/-- All branch targets are labels in a fixed finite table. -/
inductive Op (r l : ℕ) where
  | fail
  | answer
  | act (a : Act r) (next : Fin l)
  | test (src : Fin r) (zero one : Fin l)
  | equal (lhs rhs : Fin r) (no yes : Fin l)
  | draw (dst : Fin r) (next : Fin l)

structure Program (r l : ℕ) where
  code : Fin l → Op r l
  entry : Fin l
  number : Fin r
  index : Fin r
  distinct : number ≠ index

structure Bank (r l : ℕ) (H M O : Type) where
  pc : Fin l
  bits : Fin r → Bool
  ptr : Fin r → H
  top : H
  mem : M
  input : Word
  out : O

/-- These are the supervisor's low-level operations. The public step
function below fixes all of them, with no free operational parameters. -/
structure Ops (H M O : Type) where
  null : H
  succ : H → H
  eq : H → H → Bool
  load : M → H → Node H
  save : M → H → Node H → M
  blank : ℕ → O
  emit : O → Bool → O
  finish : O → Word → Option ℕ

variable {r l : ℕ} {H M O : Type}

def Ops.empty (p : Ops H M O) : Node H := ⟨false,fun _ => p.null⟩

def Ops.store (p : Ops H M O) (m : M) (a : H) (n : Node H) : M :=
  if p.eq a p.null then m else p.save m a n

def applyAct (p : Ops H M O) (s : Bank r l H M O) : Act r → Bank r l H M O
  | .skip => s
  | .set i b => {s with bits := Function.update s.bits i b}
  | .copy i j => {s with bits := Function.update s.bits i (s.bits j)}
  | .move i j => {s with ptr := Function.update s.ptr i (s.ptr j)}
  | .clear i => {s with ptr := Function.update s.ptr i p.null}
  | .fresh i =>
    let a := p.succ s.top
    {s with ptr := Function.update s.ptr i a, top := a, mem := p.save s.mem a p.empty}
  | .peek i j => {s with bits := Function.update s.bits i (p.load s.mem (s.ptr j)).bit}
  | .poke i j =>
    let n := p.load s.mem (s.ptr i)
    {s with mem := p.store s.mem (s.ptr i) {n with bit := s.bits j}}
  | .follow i j side =>
    {s with ptr := Function.update s.ptr i ((p.load s.mem (s.ptr j)).link side)}
  | .link i j side =>
    let n := p.load s.mem (s.ptr i)
    {s with mem := p.store s.mem (s.ptr i) {n with link := Function.update n.link side (s.ptr j)}}
  | .emit j => {s with out := p.emit s.out (s.bits j)}

def dispatch (p : Ops H M O) (s : Bank r l H M O) :
    Op r l → Instruction (Bank r l H M O) ℕ
  | .fail => .halt none
  | .answer => .halt (p.finish s.out s.input)
  | .act a next => .work 0 (applyAct p {s with pc := next} a)
  | .test i z o => .work 0 {s with pc := if s.bits i then o else z}
  | .equal i j n y => .work 0 {s with pc := if p.eq (s.ptr i) (s.ptr j) then y else n}
  | .draw i next =>
    .fair 0 {s with pc := next, bits := Function.update s.bits i false}
      {s with pc := next, bits := Function.update s.bits i true}

/-- Allocate the tail first, so the head is the low digit. Each input
digit has link false to the next digit, and link true to null. -/
def install (p : Ops H M O) (m : M) (top : H) : Word → H × H × M
  | [] => (p.null, top, m)
  | b :: xs =>
    let (tail,last,mem) := install p m top xs
    let a := p.succ last
    (a,a,p.save mem a ⟨b,fun side => if side then p.null else tail⟩)

def boot (p : Ops H M O) (m : M) (P : Program r l) (x y : Word) : Bank r l H M O :=
  let mem := p.save m p.null p.empty
  let (n,t,m₁) := install p mem p.null x
  let (k,u,m₂) := install p m₁ t y
  ⟨P.entry,fun _ => false,
   fun i => if i = P.number then n else if i = P.index then k else p.null,
   u,m₂,x,p.blank x.length⟩

abbrev Heap := ℕ → Node ℕ
abbrev State (r l : ℕ) := Bank r l ℕ Heap Output

def logical : Ops ℕ Heap Output where
  null := 0
  succ := Nat.succ
  eq a b := decide (a = b)
  load m a := m a
  save := Function.update
  blank := Output.blank
  emit := Output.push
  finish := Output.finish

def start (P : Program r l) (N k : ℕ) : State r l :=
  boot logical (fun _ => logical.empty) P (encode N.size N) (encode k.size k)

def step (P : Program r l) (s : State r l) : Instruction (State r l) ℕ :=
  dispatch logical s (P.code s.pc)

theorem step_unit (P : Program r l) (s : State r l) :
    match step P s with
    | .halt _ => True
    | .work e _ | .fair e _ _ => e = 0 := by
  unfold step
  cases P.code s.pc <;> simp [dispatch]

def Closed (m : Heap) (t : ℕ) : Prop := ∀ a ≤ t, ∀ b, (m a).link b ≤ t

structure Valid (s : State r l) (N : ℕ) : Prop where
  ptr : ∀ i, s.ptr i ≤ s.top
  mem : Closed s.mem s.top
  input : s.input = encode N.size N
  out : s.out.Fits s.input.length

theorem closed_save {m : Heap} {t : ℕ} (h : Closed m t) (a : ℕ) (n : Node ℕ)
    (ok : ∀ b, n.link b ≤ t) : Closed (Function.update m a n) t := by
  intro i hi b
  by_cases e : i = a
  · subst i; simpa using ok b
  · simpa [Function.update_of_ne e] using h i hi b

theorem closed_succ {m : Heap} {t : ℕ} (h : Closed m t) (n : Node ℕ)
    (ok : ∀ b, n.link b ≤ t) : Closed (Function.update m (t+1) n) (t+1) := by
  intro i hi b
  by_cases e : i = t+1
  · subst i; simpa using Nat.le_succ_of_le (ok b)
  · rw [Function.update_of_ne e]
    exact Nat.le_succ_of_le (h i (by omega) b)

theorem install_valid {m : Heap} {t : ℕ} (h : Closed m t) (x : Word) :
    let u := install logical m t x
    u.1 ≤ u.2.1 ∧ u.2.1 = t+x.length ∧ Closed u.2.2 u.2.1 := by
  induction x with
  | nil => exact ⟨Nat.zero_le _,rfl,h⟩
  | cons b x ih =>
    obtain ⟨ht,he,hm⟩ := ih
    simp only [install, List.length_cons]
    refine ⟨le_rfl, congrArg Nat.succ he, closed_succ hm _ ?_⟩
    intro side
    cases side
    · exact ht
    · exact Nat.zero_le _

theorem start_valid (P : Program r l) (N k : ℕ) :
    Valid (start P N k) N ∧ (start P N k).top = N.size + k.size := by
  let m := logical.save (fun _ => logical.empty) 0 logical.empty
  have hz : Closed m 0 := by
    apply closed_save
    · intro a ha b; exact le_rfl
    · intro b; exact le_rfl
  obtain ⟨n,nt,hn⟩ := install_valid hz (encode N.size N)
  obtain ⟨j,jt,hj⟩ := install_valid hn (encode k.size k)
  simp only [encode_length,Nat.zero_add] at nt jt
  simp only [start,boot]
  refine ⟨⟨?_,hj,rfl,Output.blank_fits _⟩,?_⟩
  · intro i
    simp only []
    split
    · exact n.trans ((Nat.le_add_right _ _).trans_eq jt.symm)
    · split
      · exact j
      · exact Nat.zero_le _
  · exact jt.trans (congrArg (· + k.size) nt)

variable {s : State r l} {N : ℕ}

theorem Valid.pc (h : Valid s N) (i : Fin l) : Valid {s with pc := i} N :=
  ⟨h.ptr,h.mem,h.input,h.out⟩

theorem Valid.bits (h : Valid s N) (b : Fin r → Bool) : Valid {s with bits := b} N :=
  ⟨h.ptr,h.mem,h.input,h.out⟩

theorem Valid.move (h : Valid s N) (i : Fin r) (a : ℕ) (ha : a ≤ s.top) :
    Valid {s with ptr := Function.update s.ptr i a} N := by
  refine ⟨?_,h.mem,h.input,h.out⟩
  intro j
  by_cases e : j = i
  · subst j; simpa using ha
  · simpa [Function.update_of_ne e] using h.ptr j

theorem Valid.store (h : Valid s N) (a : ℕ) (n : Node ℕ) (ok : ∀ b, n.link b ≤ s.top) :
    Valid {s with mem := logical.store s.mem a n} N := by
  refine ⟨h.ptr,?_,h.input,h.out⟩
  simp only [Ops.store]
  split
  · exact h.mem
  · exact closed_save h.mem a n ok

theorem Valid.act (h : Valid s N) (a : Act r) :
    Valid (applyAct logical s a) N ∧ (applyAct logical s a).top ≤ s.top + 1 := by
  constructor
  · cases a with
    | skip => exact h
    | set | copy | peek => exact h.bits _
    | move i j => exact h.move i _ (h.ptr j)
    | clear i => exact h.move i _ (Nat.zero_le _)
    | fresh i =>
      refine ⟨?_,closed_succ h.mem logical.empty (fun _ => Nat.zero_le _),h.input,h.out⟩
      intro j
      by_cases e : j = i
      · subst j; simp [applyAct]
      · simp only [applyAct,Function.update_of_ne e]
        exact Nat.le_succ_of_le (h.ptr j)
    | poke i j => exact h.store _ _ (h.mem _ (h.ptr i))
    | follow i j b => exact h.move i _ (h.mem _ (h.ptr j) b)
    | link i j b =>
      rw [applyAct]
      apply h.store
      intro side
      by_cases e : side = b
      · subst side; simpa using h.ptr j
      · simpa [logical,Function.update_of_ne e] using h.mem _ (h.ptr i) side
    | emit i => exact ⟨h.ptr,h.mem,h.input,Output.push_fits h.out _⟩
  · cases a <;> simp [applyAct, logical]

def Progress (N t : ℕ) (s : State r l) : Prop := Valid s N ∧ s.top ≤ t + 1

def Safe (N : ℕ) (d : ℕ) : Prop := 1 < d ∧ d < N ∧ d ∣ N

theorem Valid.step (h : Valid s N) (P : Program r l) :
    match BitXHeap.step P s with
    | .halt a => ∀ d, a = some d → Safe N d
    | .work _ u => Progress N s.top u
    | .fair _ u v => Progress N s.top u ∧ Progress N s.top v := by
  unfold BitXHeap.step
  cases P.code s.pc with
  | fail => simp [dispatch]
  | answer =>
    intro d e
    have hd := ((Output.finish_iff h.out).mp e).2.2
    rw [h.input,value_encode (Nat.lt_size_self _)] at hd
    exact hd
  | act a next => exact (h.pc next).act a
  | test | equal => exact ⟨h.pc _,Nat.le_succ _⟩
  | draw i next => exact ⟨⟨(h.pc next).bits _,Nat.le_succ _⟩,
      ⟨(h.pc next).bits _,Nat.le_succ _⟩⟩

theorem valid_result (P : Program r l) (N k f : ℕ) (bits : Word) (d : ℕ)
    (hit : (run (step P) f f (start P N k) bits).result = some d) : Safe N d := by
  have h := (start_valid P N k).1
  generalize start P N k = s at h hit
  induction f generalizing bits s with
  | zero =>
    have next := h.step P
    cases e : step P s <;> simp only [run,e] at hit next
    · exact next d hit
    all_goals contradiction
  | succ f ih =>
    have next := h.step P
    cases e : step P s with
    | halt a => simp only [run,e] at next hit; exact next d hit
    | work extra u =>
      have unit := step_unit P s
      simp only [e] at unit next
      simp [run,e,unit] at hit
      exact ih bits u next.1 hit
    | fair extra u v =>
      have unit := step_unit P s
      simp only [e] at unit next
      cases bits with
      | nil => simp [run,e,unit] at hit
      | cons b bs =>
        cases b <;> simp [run,e,unit] at hit
        · exact ih bs u next.1.1 hit
        · exact ih bs v next.2.1 hit

end BitXHeap

set_option linter.hashCommand false in
#print axioms BitXHeap.valid_result
