module

public import BitXHeapFrames

@[expose] public section

/-!
Every finite derivation of BitXCode.Eval is executed by the fixed heap
interpreter. `Counted` is the same derivation with a visit count: in
particular an unused conditional arm contributes zero, and recursive calls
pay for every new visit. At most 93 body instructions per visit suffice,
plus the five register clears and the outer return. The finite bound applies
to the actual uncut history, with no allowance or room assumption.
-/
namespace BitXHeap.Tree
open BitXCode
set_option autoImplicit false

inductive Counted : T → T → T → ℕ → Prop where
  | literal {ρ v} : Counted (.literal v) ρ v 1
  | env {ρ} : Counted .env ρ ρ 1
  | fst {ρ e v i} : Counted e ρ v i → Counted (.fst e) ρ v.left (i+1)
  | snd {ρ e v i} : Counted e ρ v i → Counted (.snd e) ρ v.right (i+1)
  | mk {ρ a b x y i j} : Counted a ρ x i → Counted b ρ y j →
      Counted (.mk a b) ρ (.pair x y) (i+j+1)
  | no {ρ c n y v i j} : Counted c ρ .nil i → Counted n ρ v j →
      Counted (.branch c n y) ρ v (i+j+1)
  | yes {ρ c n y a b v i j} : Counted c ρ (.pair a b) i → Counted y ρ v j →
      Counted (.branch c n y) ρ v (i+j+1)
  | lam {ρ body} : Counted (.lam body) ρ (.pair body ρ) 1
  | app {ρ f a body capture x v i j k} :
      Counted f ρ (.pair body capture) i → Counted a ρ x j →
      Counted body (.pair x (.pair body capture)) v k → Counted (.app f a) ρ v (i+j+k+1)

variable {p x y : T} {n : ℕ}

theorem counted (e : Eval p x y) : ∃ n, Counted p x y n := by
  induction e with
  | literal => exact ⟨_,.literal⟩
  | env => exact ⟨_,.env⟩
  | lam => exact ⟨_,.lam⟩
  | fst _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.fst h⟩
  | snd _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.snd h⟩
  | mk _ _ i j => obtain ⟨_,a⟩ := i; obtain ⟨_,b⟩ := j; exact ⟨_,.mk a b⟩
  | no _ _ i j => obtain ⟨_,a⟩ := i; obtain ⟨_,b⟩ := j; exact ⟨_,.no a b⟩
  | yes _ _ i j => obtain ⟨_,a⟩ := i; obtain ⟨_,b⟩ := j; exact ⟨_,.yes a b⟩
  | app _ _ _ i j k =>
    obtain ⟨_,a⟩ := i
    obtain ⟨_,b⟩ := j
    obtain ⟨_,c⟩ := k
    exact ⟨_,.app a b c⟩

theorem Counted.value (e : Counted p x y n) : Eval p x y := by
  induction e with
  | literal => exact .literal
  | env => exact .env
  | lam => exact .lam
  | fst _ h => exact .fst h
  | snd _ h => exact .snd h
  | mk _ _ h k => exact .mk h k
  | no _ _ h k => exact .no h k
  | yes _ _ h k => exact .yes h k
  | app _ _ _ h k r => exact .app h k r

variable {l : ℕ} {P : Program 32 l} {pc : Label → Fin l} {done : Fin l}

theorem eval_loop (h : Loaded P pc done) (ev : Counted p x y n) (a : Vars)
    (code : a .code = p) (env : a .env = x) :
    ∃ b, Runs P (93*n) (pc 5) a (pc 50) b ∧ b .res = y ∧ b .stack = a .stack := by
  induction ev generalizing a with
  | literal =>
    rw [T.literal] at code
    have d := dispatch_eval h a code (by decide)
    have end' := d.trans (Runs.move _ .res .data (j := pc 50) (h 23))
    exact ⟨_,end'.weaken (by decide),rfl,rfl⟩
  | env =>
    rw [T.env] at code
    have d := dispatch_eval h a code (by decide)
    have end' := d.trans (Runs.move _ .res .env (j := pc 50) (h 24))
    exact ⟨_,end'.weaken (by decide),env,rfl⟩
  | lam =>
    rw [T.lam] at code
    have d := dispatch_eval h a code (by decide)
    have end' := d.trans (Runs.pair _ .res .data .env (j := pc 34) (k := pc 35)
      (p := pc 36) (q := pc 50) (h 33) (h 34) (h 35) (h 36))
    exact ⟨_,end'.weaken (by decide),congrArg (T.pair _) env,rfl⟩
  | fst _ ih =>
    rw [T.fst] at code
    obtain ⟨b,start,bc,be,bk⟩ := project_enter h a code (by decide)
    obtain ⟨c,recur,cv,ck⟩ := ih b bc (be.trans env)
    obtain ⟨d,end',dv,dk⟩ := project_return h c false (ck.trans bk)
    exact ⟨d,((start.trans recur).trans end').weaken (by omega),
      dv.trans (congrArg T.left cv),dk⟩
  | snd _ ih =>
    rw [T.snd] at code
    obtain ⟨b,start,bc,be,bk⟩ := project_enter h a code (by decide)
    obtain ⟨c,recur,cv,ck⟩ := ih b bc (be.trans env)
    obtain ⟨d,end',dv,dk⟩ := project_return h c true (ck.trans bk)
    exact ⟨d,((start.trans recur).trans end').weaken (by omega),
      dv.trans (congrArg T.right cv),dk⟩
  | mk _ _ left right =>
    rw [T.mk] at code
    obtain ⟨b,start,bc,be,bk⟩ := first_enter h a code (by decide)
    obtain ⟨c,first,cv,ck⟩ := left b bc (be.trans env)
    obtain ⟨d,mid,dc,de,dk⟩ := second_enter h c (m := 1) (ck.trans bk) (by decide)
    obtain ⟨e,second,ev,ek⟩ := right d dc (de.trans env)
    obtain ⟨f,end',fv,fk⟩ := pair_return h e (ek.trans dk)
    exact ⟨f,((((start.trans first).trans mid).trans second).trans end').weaken (by omega),
      fv.trans (congrArg₂ T.pair cv ev),fk⟩
  | no _ _ test arm =>
    rw [T.branch] at code
    obtain ⟨b,start,bc,be,bk⟩ := first_enter h a code (by decide)
    obtain ⟨c,first,cv,ck⟩ := test b bc (be.trans env)
    obtain ⟨d,mid,dc,de,dk⟩ := branch_enter h c (ck.trans bk) false (by simp [cv])
    obtain ⟨e,second,ev,ek⟩ := arm d dc (de.trans env)
    exact ⟨e,(((start.trans first).trans mid).trans second).weaken (by omega),ev,ek.trans dk⟩
  | yes _ _ test arm =>
    rw [T.branch] at code
    obtain ⟨b,start,bc,be,bk⟩ := first_enter h a code (by decide)
    obtain ⟨c,first,cv,ck⟩ := test b bc (be.trans env)
    obtain ⟨d,mid,dc,de,dk⟩ := branch_enter h c (ck.trans bk) true (by simp [cv])
    obtain ⟨e,second,ev,ek⟩ := arm d dc (de.trans env)
    exact ⟨e,(((start.trans first).trans mid).trans second).weaken (by omega),ev,ek.trans dk⟩
  | app _ _ _ fn arg body =>
    rw [T.app] at code
    obtain ⟨b,start,bc,be,bk⟩ := first_enter h a code (by decide)
    obtain ⟨c,first,cv,ck⟩ := fn b bc (be.trans env)
    obtain ⟨d,mid,dc,de,dk⟩ := second_enter h c (m := 6) (ck.trans bk) (by decide)
    obtain ⟨e,second,ev,ek⟩ := arg d dc (de.trans env)
    rw [cv] at dk
    obtain ⟨f,apply',fc,fe,fk⟩ := apply_enter h e (ek.trans dk)
    rw [ev] at fe
    obtain ⟨g,third,gv,gk⟩ := body f fc fe
    exact ⟨g,(((((start.trans first).trans mid).trans second).trans apply').trans third).weaken
      (by omega),gv,gk.trans fk⟩

variable {s : State 32 l}

theorem eval_counted (h : Loaded P pc done) (ev : Counted p x y n)
    (entry : s.pc = pc 0) (stack : s.ptr 5 = 0) (code : Rep s.mem s.top p (s.ptr 2))
    (env : Rep s.mem s.top x (s.ptr 3)) (null : s.mem 0 = logical.empty) :
    ∃ t i, i ≤ 93*n+6 ∧ Steps P i s t ∧ t.pc = done ∧ t.ptr 5 = 0 ∧
      Rep t.mem t.top y (t.ptr 4) ∧ Stable s t := by
  obtain ⟨u,warm,ue,hu,su⟩ := enter h entry stack code env null
  obtain ⟨b,loop,res,k⟩ := eval_loop h ev (initial p x) rfl rfl
  have end' := Runs.test b .stack (j := pc 51) (k := done) (h 50) k
  obtain ⟨t,i,le,steps,te,ht,ut⟩ := (loop.trans end') ue hu
  have out := ht.ptr .res
  rw [res] at out
  have empty := ht.ptr .stack
  rw [k] at empty
  exact ⟨t,5+i,by omega,warm.trans steps,te,Rep.zero empty,out,su.trans ut⟩

theorem eval (h : ∀ i, P.code (pc i) = core pc done i) (ev : Eval p x y)
    (entry : s.pc = pc 0) (stack : s.ptr 5 = 0) (code : Rep s.mem s.top p (s.ptr 2))
    (env : Rep s.mem s.top x (s.ptr 3)) (null : s.mem 0 = logical.empty) :
    ∃ t, Segment P s t ∧ t.pc = done ∧ t.ptr 5 = 0 ∧ Rep t.mem t.top y (t.ptr 4) ∧
      Grows s t ∧ (∀ i : Fin 32, i.val < 2 ∨ 16 ≤ i.val → t.ptr i = s.ptr i) ∧
      t.bits = s.bits ∧ t.out = s.out ∧ t.input = s.input := by
  obtain ⟨_,count⟩ := counted ev
  obtain ⟨t,_,_,run,exit,k,res,st⟩ := eval_counted h count entry stack code env null
  exact ⟨t,run.segment,exit,k,res,st.toGrows,st.ptr,st.bits,st.out,st.input⟩

end BitXHeap.Tree

set_option linter.hashCommand false in
#print axioms BitXHeap.Tree.eval
set_option linter.hashCommand false in
#print axioms BitXHeap.Tree.eval_counted
