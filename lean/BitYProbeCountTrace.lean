module

public import BitYProbeCountRead
public import BitXCodeSeq
public import BitYBirdTable

@[expose] public section

/-! Local contracts for the stopped paid retry loop. One contract is
needed only at a time the reader is called. Report closures see only
successfully loaded packets. -/
namespace BitYProbeCount
open BitXCode BitYCost BitProbePaidLoops
variable {α β : Type} {Q : Rel β} {word : List Bool → Option (α × List Bool)}
  {report : α → Option β × ℕ} {u v x : T} {k K K' : ℕ} {bits : List Bool}

def Response (Q : Rel β) (report : α → Option β × ℕ) (v : T) (K : ℕ) :
    Option (α × List Bool) → T → Prop
  | none,t => t = .nil
  | some (a,last),t => ∃ input output, t = .pair (.pair input (.bits last)) .nil ∧
    Call v input (.pair output (num (report a).2)) K ∧ RO Q (report a).1 output

def Trial (Q : Rel β) (word : List Bool → Option (α × List Bool))
    (report : α → Option β × ℕ) (u v : T) (K : ℕ) (bits : List Bool) :=
  ∃ t, Call u (.bits bits) t K ∧ Response Q report v K (word bits) t

def Chain (Q : Rel β) (word : List Bool → Option (α × List Bool))
    (report : α → Option β × ℕ) (u v : T) (K : ℕ) : ℕ → List Bool → Prop
  | 0,_ => True
  | n+1,bs => Trial Q word report u v K bs ∧ ∀ a tail, word bs = some (a,tail) →
    (report a).1 = none → Chain Q word report u v K n tail

theorem Trial.mono (h : Trial Q word report u v K bits) (le : K ≤ K') :
    Trial Q word report u v K' bits := by
  obtain ⟨t,ht,r⟩ := h
  refine ⟨t,ht.mono le,?_⟩
  rcases hw : word bits with _ | ⟨a,tail⟩ <;> rw [hw] at r
  · exact r
  obtain ⟨i,o,eq,c,z⟩ := r
  exact ⟨i,o,eq,c.mono le,z⟩

theorem Chain.mono (h : Chain Q word report u v K k bits) (le : K ≤ K') :
    Chain Q word report u v K' k bits := by
  induction k generalizing bits with
  | zero => trivial
  | succ k ih =>
    rw [Chain] at h ⊢
    exact ⟨h.1.mono le,fun a t ht ha => ih (h.2 a t ht ha)⟩

theorem Chain.uniform (h : ∀ bs, Trial Q word report u v K bs) :
    Chain Q word report u v K k bits := by
  induction k generalizing bits with
  | zero => trivial
  | succ k ih =>
    rw [Chain]
    exact ⟨h _,fun _ _ _ _ => ih⟩

theorem Chain.exists_cost {R : Rel α}
    (hw : Arrow (RL RB) (fun _ => RO (RP R (RL RB))) word u)
    (hr : Arrow R (fun _ => RP (RO Q) RN) report v) :
    ∃ K, Chain Q word report u v K k bits := by
  induction k generalizing bits with
  | zero => exact ⟨0,trivial⟩
  | succ k ih =>
    obtain ⟨t,et,ht⟩ := hw bits _ (bool_bits bits)
    obtain ⟨c,hc⟩ := BitYBird.call_exists et
    rcases eq : word bits with _ | ⟨a,tail⟩ <;> rw [eq] at ht
    · refine ⟨c,?_⟩
      rw [Chain]
      exact ⟨⟨t,hc,eq.symm ▸ ht⟩,fun _ _ g => by rw [eq] at g; contradiction⟩
    obtain ⟨_,rfl,i,l,rfl,hi,hl⟩ := ht
    rw [input_eq hl] at hc
    obtain ⟨_,ev,o,_,rfl,ho,rfl⟩ := hr a _ hi
    obtain ⟨d,hd⟩ := BitYBird.call_exists ev
    obtain ⟨e,he⟩ := ih (bits:=tail)
    refine ⟨c+d+e,?_⟩
    rw [Chain]
    refine ⟨⟨_,hc.mono (by omega),?_⟩,?_⟩
    · rw [eq]
      exact ⟨i,o,rfl,hd.mono (by omega),ho⟩
    · intro b t g _
      rw [eq] at g
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj g)
      exact he.mono (by omega)

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.Chain.exists_cost
