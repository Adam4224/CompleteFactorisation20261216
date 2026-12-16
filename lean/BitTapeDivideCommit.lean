module

public import BitTapeDivideCore

@[expose] public section

/-! Install the new dividend and prepend the next quotient coefficient.
No previously produced quotient word is traversed. -/
namespace BitTape.Divide.Commit
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

inductive PC where
  | clear | stage | store | grab | prepend | done
  deriving DecidableEq
instance : Fintype PC :=
  ⟨{.clear,.stage,.store,.grab,.prepend,.done},by intro i;cases i <;> simp⟩

def rule : Rule Stack Cell PC
  | .clear,h =>
    match h (.inl .p),h (.inl .sel),h (.inl .t) with
    | none,none,none => (.stage,idle)
    | _,_,_ => (.clear,act fun
        | .p | .sel | .t => .pop
        | _ => .stay)
  | .stage,h =>
    match h (.inl .u) with
    | none => (.store,idle)
    | some z => (.stage,act fun
      | .u => .pop
      | .tmp => .push z
      | _ => .stay)
  | .store,h =>
    match h (.inl .tmp) with
    | none => (.grab,idle)
    | some z => (.store,act fun
      | .tmp => .pop
      | .p => .push z
      | _ => .stay)
  | .grab,h =>
    match h (.inl .c) with
    | none => (.prepend,idle)
    | some z => (.grab,act fun
      | .c => .pop
      | .tmp => .push z
      | _ => .stay)
  | .prepend,h =>
    match h (.inl .tmp) with
    | none => (.done,idle)
    | some z => (.prepend,act fun
      | .tmp => .pop
      | .q => .push z
      | _ => .stay)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl
abbrev Run := Runs rule

def scratch (m : Mem) (x y z : L) := bank {m with p:=x,sel:=y,t:=z}

theorem clear (m : Mem) (x y z : L) :
    Run .clear (scratch m x y z) .stage (scratch m [] [] []) (x.length+y.length+z.length+1) := by
  by_cases eq : x=[] ∧ y=[] ∧ z=[]
  · obtain ⟨rfl,rfl,rfl⟩ := eq
    exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  have step : Run .clear (scratch m x y z) .clear (scratch m x.tail y.tail z.tail) 1 := by
    apply Runs.one
    · cases x <;> cases y <;> cases z <;> first | rfl | contradiction
    · intro i
      have cmd : (rule .clear (peek (scratch m x y z))).2 = act (fun
          | .p | .sel | .t => .pop
          | _ => .stay) := by
        cases x <;> cases y <;> cases z <;> first | rfl | simp at eq
      rw [cmd]
      rcases i with i|i <;> cases i <;> rfl
  have lt : x.tail.length+y.tail.length+z.tail.length < x.length+y.length+z.length := by
    simp only [List.length_tail]
    simp only [←List.length_eq_zero_iff] at eq
    omega
  exact (step.trans (clear m x.tail y.tail z.tail)).mono (by omega)
termination_by x.length+y.length+z.length


theorem stage (m : Mem) (x y : L) :
    Run .stage (bank {m with u:=x,tmp:=y})
      .store (bank {m with u:=[],tmp:=x.reverse++y}) (x.length+1) := by
  induction x generalizing y with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons z x ih =>
    have h : Run .stage (bank {m with u:=z::x,tmp:=y})
        .stage (bank {m with u:=x,tmp:=z::y}) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (z::y))).mono (by omega)

theorem store (m : Mem) (x y : L) :
    Run .store (bank {m with tmp:=x,p:=y})
      .grab (bank {m with tmp:=[],p:=x.reverse++y}) (x.length+1) := by
  induction x generalizing y with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons z x ih =>
    have h : Run .store (bank {m with tmp:=z::x,p:=y})
        .store (bank {m with tmp:=x,p:=z::y}) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (z::y))).mono (by omega)

theorem grab (m : Mem) (x y : L) :
    Run .grab (bank {m with c:=x,tmp:=y})
      .prepend (bank {m with c:=[],tmp:=x.reverse++y}) (x.length+1) := by
  induction x generalizing y with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons z x ih =>
    have h : Run .grab (bank {m with c:=z::x,tmp:=y})
        .grab (bank {m with c:=x,tmp:=z::y}) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (z::y))).mono (by omega)

theorem prepend (m : Mem) (x y : L) :
    Run .prepend (bank {m with tmp:=x,q:=y})
      .done (bank {m with tmp:=[],q:=x.reverse++y}) (x.length+1) := by
  induction x generalizing y with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons z x ih =>
    have h : Run .prepend (bank {m with tmp:=z::x,q:=y})
        .prepend (bank {m with tmp:=x,q:=z::y}) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (z::y))).mono (by omega)

theorem run (m : Mem) (p sel t u c q : L) :
    Run .clear (bank {m with p,sel,t,u,c,q,tmp:=[]})
      .done (bank {m with p:=u,sel:=[],t:=[],u:=[],c:=[],q:=c++q,tmp:=[]})
      (p.length+sel.length+t.length+2*u.length+2*c.length+5) := by
  let w := {m with p:=[],sel:=[],t:=[],u:=[],c,q,tmp:=[]}
  have a := clear {w with u} p sel t
  have b := stage w u []
  have d := store w u.reverse []
  let v := {w with p:=u,c:=[]}
  have e := grab v c []
  have f := prepend v c.reverse q
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at b d e f
  apply ((((a.trans b).trans d).trans e).trans f).mono
  omega

end BitTape.Divide.Commit
#print axioms BitTape.Divide.Commit.run
