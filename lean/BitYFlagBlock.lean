module

public import BitYFlagList

@[expose] public section

/-! A block is a materialized list of tree values with polynomial
length. Nested passes charge the sum of their actual output lengths. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open BitYProbeCount (packList fstFast sndFast request)
open BitYSparseCode (push)
variable {S U α : Type} {e x y : S → T} {w n : S → ℕ}

open BitYSparseMount (append_run flat_run appendBody flatBody vec)

structure Block (e : S→T) (w : S→ℕ) (out : S→List T) : Prop where
  len : Small w (fun s=>(out s).length)
  fast : Fast e w (fun s=>packList (out s))

theorem pack_vec (xs : List T) : vec id xs=packList xs := by
  simpa only [List.map_id] using vec_pack id xs

variable {R : Rel α} {xs : S→List α} {a b : S→List T}

theorem Block.nil : Block e w (fun _=>[]) := ⟨Small.const 0,Fast.const .nil⟩

theorem Block.cons (hx : Fast e w x) (h : Block e w a) :
    Block e w (fun s=>x s::a s) :=
  ⟨h.len.add (.const 1),hx.pair h.fast⟩

theorem Block.eq (h : Block e w a) (eq : ∀ s,a s=b s) : Block e w b := funext eq ▸ h

theorem Block.append (u : Block e w a) (v : Block e w b) :
    Block e w (fun s=>a s++b s) := by
  constructor
  · exact (u.len.add v.len).mono (fun s=>List.length_append.le)
  obtain ⟨p,_,hp,run⟩ := u.fast.pair v.fast
  refine ⟨.app (.lam appendBody) p,_,
    (((Small.const 1).add hp).add ((u.len.mul (.const 22)).add (.const 8))).add (.const 1),?_⟩
  intro s c
  have z := append_run id (a s) (b s) (.pair (e s) c)
  simp only [pack_vec] at z
  exact .app .lam (run s c) z

theorem Block.map (h : Sequence R e w xs) (f : S→α→T)
    (each : Fast (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun r=>f r.src r.a)) :
    Block e w (fun s=>(xs s).map (f s)) :=
  ⟨h.len.mono (fun s=>by simp),h.map f each⟩

theorem each_rep {ys : List α} {t : T} (r : RL R ys t) {a : α} (mem : a∈ys) :
    ∃ z,R a z := by
  induction ys generalizing t with
  | nil => cases mem
  | cons b ys ih =>
    obtain ⟨v,t,rfl,hb,ht⟩ := r
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨v,hb⟩
    · exact ih ht mem

theorem Block.flat (h : Sequence R e w xs) (f : S→α→List T)
    (each : Block (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun r=>f r.src r.a)) :
    Block e w (fun s=>((xs s).map (f s)).flatten) := by
  obtain ⟨d,hb⟩ := each.len
  obtain ⟨x,_,r⟩ := h.get
  have bound : Small w (fun s=>((xs s).map (f s)).flatten.length) := by
    refine (h.len.mul ((Small.scale.add (.const 2)).pow d)).mono ?_
    intro s
    rw [List.length_flatten,List.map_map]
    apply BitFlagLists.sum_bound
    intro a ha
    obtain ⟨z,hz⟩ := each_rep (r s) ha
    exact hb ⟨s,a,ha,z,hz⟩
  have y := h.map (fun s a=>packList (f s a)) each.fast
  obtain ⟨p,_,hp,run⟩ := y
  refine ⟨bound,.app (.lam flatBody) p,_,
    (((Small.const 1).add hp).add (((bound.mul (.const 22)).add
      (h.len.mul (.const 24))).add (.const 6))).add (.const 1),?_⟩
  intro s c
  have z := flat_run id ((xs s).map (f s)) (.pair (e s) c)
  have he : vec id = packList := funext pack_vec
  rw [he,vec_pack,List.map_map,List.length_map] at z
  exact .app .lam (run s c) z

theorem Sequence.length (h : Sequence R e w xs) :
    Num e w (fun s=>(xs s).length) := by
  obtain ⟨x,⟨p,_,hp,hp'⟩,rep⟩ := h.get
  have list (ys : List α) (t : T) (r : RL R ys t) : ∃ vs : List T,
      vec id vs=t ∧ vs.length=ys.length := by
    induction ys generalizing t with
    | nil => exact ⟨[],(show t=.nil from r).symm,rfl⟩
    | cons a ys ih =>
      obtain ⟨v,t,rfl,_,ht⟩ := r
      obtain ⟨vs,rfl,len⟩ := ih t ht
      exact ⟨v::vs,rfl,congrArg Nat.succ len⟩
  have tick := (Small.const 256).mul (h.len.bits.add (.const 1))
  refine Num.of_small h.len ⟨.app (.lam BitYSparseMount.lengthBody) p,_,
    (((Small.const 1).add hp).add ((h.len.mul (tick.add (.const 15))).add (.const 5))).add (.const 1),?_⟩
  intro s c
  obtain ⟨vs,ht,len⟩ := list _ _ (rep s)
  have z := BitYSparseMount.length_run id vs len.le (.pair (e s) c)
  rw [ht,len] at z
  exact .app .lam (hp' s c) z

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.Block.flat
