module

public import BitXHeapCore

@[expose] public section

/-! A small symbolic register calculus for proving the fixed program.
Its transitions carry explicit heap-instruction bounds. -/
namespace BitXHeap.Tree
open BitXCode
set_option autoImplicit false

inductive R where
  | code | env | res | stack | tag | data | tmp
  deriving DecidableEq

def R.loc : R → Fin 32
  | .code => 2
  | .env => 3
  | .res => 4
  | .stack => 5
  | .tag => 6
  | .data => 7
  | .tmp => 8

theorem R.loc_eq (i j : R) : i.loc = j.loc ↔ i = j := by cases i <;> cases j <;> decide
theorem R.loc_ne (i : R) : i.loc ≠ 15 := by cases i <;> decide
theorem R.zero_ne (i : R) : (14 : Fin 32) ≠ i.loc := by cases i <;> decide

abbrev Vars := R → T

def set (a : Vars) (i : R) (v : T) : Vars := fun j => if j = i then v else a j

def side (v : T) (b : Bool) : T := if b then v.right else v.left

variable {l : ℕ} {P : Program 32 l} {s t u : State 32 l}

inductive Steps (P : Program 32 l) : ℕ → State 32 l → State 32 l → Prop where
  | refl (s : State 32 l) : Steps P 0 s s
  | cons {s t u : State 32 l} {n : ℕ} (e : step P s = .work 0 t) (k : Steps P n t u) : Steps P (n+1) s u

variable {m n : ℕ}

theorem Steps.trans (h : Steps P n s t) (k : Steps P m t u) : Steps P (n+m) s u := by
  induction h with
  | refl => simpa using k
  | cons e _ ih => rw [Nat.succ_add]; exact .cons e (ih k)

theorem Steps.segment (h : Steps P n s t) : Segment P s t := by
  induction h with
  | refl => exact .refl _
  | cons e _ ih => exact .cons e ih

def Saved (i : Fin 32) : Prop := i.val < 2 ∨ 16 ≤ i.val

theorem Saved.ne {i : Fin 32} (h : Saved i) (j : R) : i ≠ j.loc := by
  intro e
  subst i
  cases j <;> revert h <;> unfold Saved <;> decide

structure Stable (s t : State 32 l) : Prop extends Grows s t where
  ptr : ∀ i, Saved i → t.ptr i = s.ptr i
  bits : t.bits = s.bits
  out : t.out = s.out
  input : t.input = s.input

theorem Stable.refl (s : State 32 l) : Stable s s :=
  ⟨.refl _,fun _ _ => rfl,rfl,rfl,rfl⟩

theorem Stable.trans (h : Stable s t) (k : Stable t u) : Stable s u :=
  ⟨h.toGrows.trans k.toGrows,fun i hi => (k.ptr i hi).trans (h.ptr i hi),
    k.bits.trans h.bits,k.out.trans h.out,k.input.trans h.input⟩

structure Holds (a : Vars) (s : State 32 l) : Prop where
  null : s.mem 0 = logical.empty
  zero : s.ptr 14 = 0
  ptr : ∀ i, Rep s.mem s.top (a i) (s.ptr i.loc)

variable {a b c : Vars} {i j k : Fin l}

def Runs (P : Program 32 l) (n : ℕ) (i : Fin l) (a : Vars) (j : Fin l) (b : Vars) : Prop :=
  ∀ ⦃s : State 32 l⦄, s.pc = i → Holds a s →
    ∃ t m, m ≤ n ∧ Steps P m s t ∧ t.pc = j ∧ Holds b t ∧ Stable s t

theorem Runs.trans (h : Runs P n i a j b) (g : Runs P m j b k c) :
    Runs P (n+m) i a k c := by
  intro s q d
  obtain ⟨t,x,lx,u,y,z,st⟩ := h q d
  obtain ⟨v,r,lr,p,f,e,tv⟩ := g y z
  exact ⟨v,x+r,Nat.add_le_add lx lr,u.trans p,f,e,st.trans tv⟩

theorem Runs.weaken (h : Runs P n i a j b) (le : n ≤ m) : Runs P m i a j b := by
  intro s q d
  obtain ⟨t,x,lx,u,y,z,st⟩ := h q d
  exact ⟨t,x,lx.trans le,u,y,z,st⟩

theorem Holds.set (h : Holds a s) (p : Fin l) (dst : R) {x : T} {q : ℕ}
    (rep : Rep s.mem s.top x q) :
    let t := {s with pc := p,ptr := Function.update s.ptr dst.loc q}
    Holds (Tree.set a dst x) t ∧ Stable s t := by
  refine ⟨⟨h.null,?_,?_⟩,⟨⟨le_rfl,fun _ _ => rfl⟩,?_,rfl,rfl,rfl⟩⟩
  · simpa [Function.update_of_ne dst.zero_ne] using h.zero
  · intro j
    by_cases e : j = dst
    · subst j; simpa [Tree.set] using rep
    · simpa [Tree.set,e,Function.update_of_ne (mt (R.loc_eq j dst).mp e)] using h.ptr j
  · intro i hi
    exact Function.update_of_ne (hi.ne dst) _ _

theorem Runs.move (a : Vars) (d x : R) (e : P.code i = .act (.move d.loc x.loc) j) :
    Runs P 1 i a j (set a d (a x)) := by
  intro s q h
  obtain ⟨p,t⟩ := h.set j d (h.ptr x)
  exact ⟨_,1,le_rfl,.cons (by rw [step,q,e]; rfl) (.refl _),rfl,p,t⟩

theorem Runs.clear (a : Vars) (d : R) (e : P.code i = .act (.clear d.loc) j) :
    Runs P 1 i a j (set a d .nil) := by
  intro s q h
  obtain ⟨p,t⟩ := h.set j d .nil
  exact ⟨_,1,le_rfl,.cons (by rw [step,q,e]; rfl) (.refl _),rfl,p,t⟩

theorem Rep.child {m : Heap} {t q : ℕ} {x : T} (h : Rep m t x q) (b : Bool)
    (null : m 0 = logical.empty) : Rep m t (side x b) ((m q).link b) := by
  cases h with
  | nil => rw [null]; cases b <;> exact .nil
  | pair _ _ hx hy => cases b; exact hx; exact hy

theorem Runs.follow (a : Vars) (d x : R) (b : Bool)
    (e : P.code i = .act (.follow d.loc x.loc b) j) :
    Runs P 1 i a j (set a d (side (a x) b)) := by
  intro s q h
  obtain ⟨p,t⟩ := h.set j d ((h.ptr x).child b h.null)
  exact ⟨_,1,le_rfl,.cons (by rw [step,q,e]; rfl) (.refl _),rfl,p,t⟩

theorem Runs.test (a : Vars) (x : R) (e : P.code i = .equal x.loc 14 j k)
    (le : a x = .nil) : Runs P 1 i a k a := by
  intro s q h
  have hx := h.ptr x
  rw [le] at hx
  refine ⟨{s with pc := k},1,le_rfl,.cons ?_ (.refl _),rfl,⟨h.null,h.zero,h.ptr⟩,
    ⟨⟨le_rfl,fun _ _ => rfl⟩,fun _ _ => rfl,rfl,rfl,rfl⟩⟩
  simp [step,q,e,dispatch,logical,hx.zero,h.zero]

theorem Runs.nonempty (a : Vars) (x : R) (e : P.code i = .equal x.loc 14 j k)
    (ne : a x ≠ .nil) : Runs P 1 i a j a := by
  intro s q h
  have hx := h.ptr x
  have z : s.ptr x.loc ≠ 0 := by
    cases ch : a x with
    | nil => contradiction
    | pair => rw [ch] at hx; exact Nat.ne_of_gt hx.pos
  refine ⟨{s with pc := j},1,le_rfl,.cons ?_ (.refl _),rfl,⟨h.null,h.zero,h.ptr⟩,
    ⟨⟨le_rfl,fun _ _ => rfl⟩,fun _ _ => rfl,rfl,rfl,rfl⟩⟩
  simp [step,q,e,dispatch,logical,z,h.zero]

end BitXHeap.Tree
