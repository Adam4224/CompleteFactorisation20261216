module

public import BitTapeDrawBlock

@[expose] public section

/-! Reverse the two-phase compiler at a completed call. A halted
physical execution reconstructs an exact chronological stack trace.
Each genuine stack step accounts for two physical transitions. -/
namespace BitTape.Draw
variable {I Γ Q : Type}

theorem load_injective : Function.Injective (load (Γ:=Γ)) := by
  intro x y
  induction x generalizing y with
  | nil =>
    intro h
    have e := congrArg (fun t => t.head) h
    rw [load_head,load_head] at e
    cases y <;> first | rfl | contradiction
  | cons c x ih =>
    intro h
    have e := congrArg (fun t => t.head) h
    rw [load_head,load_head] at e
    cases y with
    | nil => contradiction
    | cons d y =>
      have eq : c=d := Option.some.inj e
      have a := local_step (.pop : Cmd Γ) (c::x)
      rw [h,local_step] at a
      have tail : y=x := ih a.symm |>.symm
      rw [eq,tail]

theorem enter_injective {q : Q} {x y : Store I Γ} {p c : ℕ}
    (h : enter q x p=enter q y c) : x=y ∧ p=c := by
  have t := congrArg State.tapes h
  exact ⟨funext fun i => load_injective (congrFun t i),congrArg State.cursor h⟩

theorem covers_eq {p : ℕ} {w : Stream} {bs cs : List Bool} (a : Covers w p bs)
    (b : Covers w p cs) (e : bs.length=cs.length) : bs=cs := by
  induction bs generalizing cs p with
  | nil => cases cs <;> first | rfl | contradiction
  | cons x bs ih =>
    cases cs with
    | nil => contradiction
    | cons y cs =>
      rw [List.length_cons,List.length_cons] at e
      rw [a.1.symm.trans b.1,ih a.2 b.2 (Nat.succ.inj e)]

variable [DecidableEq Q] {P : Rule I Γ Q} {done q : Q} {m s : Store I Γ} {p c k : ℕ} {w : Stream}

theorem reconstruct (h : ((compile P done).next w)^[k] (enter q m p) = enter done s c) :
    ∃ bs a, Runs P q m done s bs a ∧ Covers w p bs ∧ p+bs.length=c ∧ 2*a≤k := by
  induction k using Nat.strongRecOn generalizing q m p with
  | ind k ih =>
    by_cases same : q=done
    · subst q
      have st : (compile P done).stop (enter done m p).control=true := by simp [compile,enter]
      rw [Machine.fixed st] at h
      obtain ⟨rfl,rfl⟩ := enter_injective h
      exact ⟨[],0,.refl _ _,trivial,rfl,Nat.zero_le _⟩
    cases k with
    | zero =>
      have e : (Sum.inl q : Control I Γ Q)=.inl done := congrArg State.control h
      exact (same (Sum.inl.inj e)).elim
    | succ k =>
      cases k with
      | zero =>
        have e := congrArg State.control h
        simp [Machine.next,compile,enter,same] at e
      | succ k =>
        rw [show k+1+1=k+2 by rfl,Function.iterate_add_apply,twice same] at h
        let t := step P q m (w p)
        have e : Runs P q m t.1 t.2.1 t.2.2 1 := .single (w p) rfl
        have a : Covers w p t.2.2 := by
          cases z : (P q (peek m)).1 <;> simp [t,step,z,Covers]
        obtain ⟨xs,b,v,f,d,le⟩ := ih k (by omega) h
        change p+t.2.2.length+xs.length=c at d
        exact ⟨t.2.2++xs,1+b,e.trans v,covers_append.mpr ⟨a,f⟩,
          by rw [List.length_append,←Nat.add_assoc,d],by omega⟩

theorem uncompile (h : (compile P done).Halts w (enter q m p) (enter done s c) k) :
    ∃ bs a, Runs P q m done s bs a ∧ Covers w p bs ∧ p+bs.length=c ∧ 2*a≤k := by
  obtain ⟨_,u,le,e,_⟩ := h
  obtain ⟨bs,a,v,f,d,t⟩ := reconstruct e
  exact ⟨bs,a,v,f,d,t.trans le⟩

namespace Block
variable {B : Block I} {x y : Store I Cell} {n : ℕ} {bs : List Bool}

theorem of_halts (h : (compile B.rule B.done).Halts w
    (enter B.start (BitTape.Block.fill B.Aux x) p) (enter B.done (BitTape.Block.fill B.Aux y) c) k) :
    ∃ bs, B.Exec x y bs (k/2) ∧ Covers w p bs ∧ p+bs.length=c := by
  obtain ⟨a,d,r,f,g,le⟩ := uncompile h
  exact ⟨a,r.mono (by omega),f,g⟩

theorem tight (e : Covers w p bs)
    (hit : (compile B.rule B.done).Halts w (enter B.start (BitTape.Block.fill B.Aux x) p)
      (enter B.done (BitTape.Block.fill B.Aux y) (p+bs.length)) k) : B.Exec x y bs (k/2) := by
  obtain ⟨a,h,f,g⟩ := of_halts hit
  rwa [covers_eq f e (Nat.add_left_cancel g)] at h

theorem tighten (_h : B.Exec x y bs n) (e : Covers w p bs)
    (hit : (compile B.rule B.done).Halts w (enter B.start (BitTape.Block.fill B.Aux x) p)
      (enter B.done (BitTape.Block.fill B.Aux y) (p+bs.length)) k) : B.Exec x y bs (k/2) :=
  tight e hit

end Block
end BitTape.Draw
#print axioms BitTape.Draw.uncompile
#print axioms BitTape.Draw.Block.tighten
