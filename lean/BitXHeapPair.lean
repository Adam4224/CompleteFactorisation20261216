module

public import BitXHeapRegs

@[expose] public section

/-! Four-instruction constructor. Only register 15 refers to the node
during construction. In particular the destination can alias either source.
The bound counts both link installations, including for nil children. -/
namespace BitXHeap.Tree
open BitXCode
set_option autoImplicit false

variable {l : ℕ} {P : Program 32 l} {i j k p q : Fin l} {s : State 32 l}

def jump (s : State 32 l) (a : Act 32) (j : Fin l) :=
  applyAct logical {s with pc := j} a

theorem jump_pc (s : State 32 l) (a : Act 32) (j : Fin l) : (jump s a j).pc = j := by
  cases a <;> rfl

theorem jump_eq (h : s.pc = i) {a : Act 32} (e : P.code i = .act a j) :
    step P s = .work 0 (jump s a j) := by rw [step,h,e]; rfl

theorem Runs.pair (a : Vars) (d x y : R)
    (e : P.code i = .act (.fresh 15) j)
    (f : P.code j = .act (.link 15 x.loc false) k)
    (g : P.code k = .act (.link 15 y.loc true) p)
    (h : P.code p = .act (.move d.loc 15) q) :
    Runs P 4 i a q (set a d (.pair (a x) (a y))) := by
  intro s pc hs
  let s₁ := jump s (.fresh 15) j
  let s₂ := jump s₁ (.link 15 x.loc false) k
  let s₃ := jump s₂ (.link 15 y.loc true) p
  let t := jump s₃ (.move d.loc 15) q
  have run : Steps P 4 s t :=
    .cons (jump_eq pc e) (.cons (jump_eq (jump_pc _ _ _) f)
      (.cons (jump_eq (jump_pc _ _ _) g) (.cons (jump_eq (jump_pc _ _ _) h) (.refl _))))
  have top : t.top = s.top+1 := rfl
  have mem : ∀ z ≤ s.top, t.mem z = s.mem z := by
    intro z hz
    have ne : z ≠ s.top+1 := by omega
    simp [t,s₃,s₂,s₁,jump,applyAct,Ops.store,logical,ne,Function.update_of_ne]
  have grows : Grows s t := ⟨Nat.le_succ _,mem⟩
  have left : (t.mem (s.top+1)).link false = s.ptr x.loc := by
    simp [t,s₃,s₂,s₁,jump,applyAct,Ops.store,logical,
      Function.update_of_ne x.loc_ne]
  have right : (t.mem (s.top+1)).link true = s.ptr y.loc := by
    simp [t,s₃,s₂,s₁,jump,applyAct,Ops.store,logical,
      Function.update_of_ne y.loc_ne]
  have created : Rep t.mem t.top (.pair (a x) (a y)) (s.top+1) := by
    refine .pair (by omega) top.ge ?_ ?_
    · rw [left]; exact (hs.ptr x).grow grows
    · rw [right]; exact (hs.ptr y).grow grows
  have keep (z : Fin 32) (hd : z ≠ d.loc) (ha : z ≠ 15) : t.ptr z = s.ptr z := by
    simp [t,s₃,s₂,s₁,jump,applyAct,Function.update_of_ne hd,Function.update_of_ne ha]
  refine ⟨t,4,le_rfl,run,rfl,⟨(mem 0 (Nat.zero_le _)).trans hs.null,
    (keep 14 d.zero_ne (by decide)).trans hs.zero,?_⟩,⟨grows,?_,rfl,rfl,rfl⟩⟩
  · intro z
    by_cases eq : z = d
    · subst z
      have dest : t.ptr d.loc = s.top+1 := by simp [t,s₃,s₂,s₁,jump,applyAct,logical]
      rw [dest]
      simpa [set] using created
    · rw [keep _ (mt (R.loc_eq _ _).mp eq) z.loc_ne]
      simpa [set,eq] using (hs.ptr z).grow grows
  · intro z hz
    apply keep z (hz.ne d)
    intro e
    subst z
    exact (by decide : ¬((15 : Fin 32).val < 2 ∨ 16 ≤ (15 : Fin 32).val)) hz

def initial (p x : T) : Vars
  | .code => p
  | .env => x
  | _ => .nil

variable {pc : Label → Fin l} {done : Fin l}

def Loaded (P : Program 32 l) (pc : Label → Fin l) (done : Fin l) : Prop :=
  ∀ i, P.code (pc i) = core pc done i

theorem enter (h : Loaded P pc done) {p x : T}
    (entry : s.pc = pc 0) (stack : s.ptr 5 = 0)
    (code : Rep s.mem s.top p (s.ptr 2)) (env : Rep s.mem s.top x (s.ptr 3))
    (null : s.mem 0 = logical.empty) :
    ∃ t, Steps P 5 s t ∧ t.pc = pc 5 ∧ Holds (initial p x) t ∧ Stable s t := by
  let s₁ := jump s (.clear 4) (pc 1)
  let s₂ := jump s₁ (.clear 6) (pc 2)
  let s₃ := jump s₂ (.clear 7) (pc 3)
  let s₄ := jump s₃ (.clear 8) (pc 4)
  let t := jump s₄ (.clear 14) (pc 5)
  have run : Steps P 5 s t := by
    refine .cons (jump_eq entry (a := .clear 4) (j := pc 1) (h 0)) ?_
    refine .cons (jump_eq (jump_pc _ _ _) (a := .clear 6) (j := pc 2) (h 1)) ?_
    refine .cons (jump_eq (jump_pc _ _ _) (a := .clear 7) (j := pc 3) (h 2)) ?_
    refine .cons (jump_eq (jump_pc _ _ _) (a := .clear 8) (j := pc 4) (h 3)) ?_
    exact .cons (jump_eq (jump_pc _ _ _) (a := .clear 14) (j := pc 5) (h 4)) (.refl _)
  refine ⟨t,run,rfl,⟨null,?_,?_⟩,⟨⟨le_rfl,fun _ _ => rfl⟩,?_,rfl,rfl,rfl⟩⟩
  · simp [t,s₄,s₃,s₂,s₁,jump,applyAct,logical]
  · intro i
    cases i <;> simp [t,s₄,s₃,s₂,s₁,jump,applyAct,logical,initial,R.loc,stack]
    all_goals first | exact code | exact env | exact .nil
  · intro i keep
    have hn (j : Fin 32) (lo : 2 ≤ j.val) (hi : j.val < 16) : i ≠ j := by
      unfold Saved at keep; omega
    simp only [t,s₄,s₃,s₂,s₁,jump,applyAct]
    rw [Function.update_of_ne (hn _ (by decide) (by decide)),
        Function.update_of_ne (hn _ (by decide) (by decide)),
        Function.update_of_ne (hn _ (by decide) (by decide)),
        Function.update_of_ne (hn _ (by decide) (by decide)),
        Function.update_of_ne (hn _ (by decide) (by decide))]

end BitXHeap.Tree
