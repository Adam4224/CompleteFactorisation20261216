module

public import BitYFlagBlock

@[expose] public section

/-! A uniform local input size suffices for the record, word and
factor traversals. The parent label is never evaluated. -/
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

open BitYPublic (RPair RAtom RWord RRecords)
open BitFlagScan (walk atom record pair hit length_le parts)


abbrev Rec := (ℕ×ℕ)×Word
abbrev RRec := RP RPair RWord

structure Series (R : Rel α) (meter : α→BitFlagScan.Meter)
    (e : S→T) (w : S→ℕ) (xs : S→List α) : Prop where
  size : ∀ s,(walk meter (xs s)).bits ≤ w s
  get : ∃ x,Fast e w x ∧ ∀ s,RL R (xs s) (x s)

variable {R : Rel α} {meter : α→BitFlagScan.Meter} {xs : S→List α}

theorem Series.seq (h : Series R meter e w xs) : Sequence R e w xs :=
  ⟨Small.scale.mono (fun s=>(length_le _ _).trans (h.size s)),h.get⟩

theorem Series.pull (h : Series R meter e w xs) (r : U→S) {b : U→T}
    (hb : Fast b (w ∘ r) (e ∘ r)) :
    Series R meter b (w ∘ r) (fun u=>xs (r u)) :=
  ⟨fun u=>h.size (r u),(h.seq.pull r hb).get⟩

theorem Series.each (h : Series R meter e w xs) (z : Link R xs) :
    (meter z.a).bits ≤ Link.width w z := hit (h.size z.src) z.mem

theorem projection {β : Type} {P : Rel β} {a : S→α} {b : S→β}
    (h : ∀ s,RP R P (a s,b s) (x s)) :
    (∀ s,R (a s) (x s).left) ∧ (∀ s,P (b s) (x s).right) := by
  constructor <;> intro s <;> obtain ⟨u,v,ev,h₁,h₂⟩ := h s <;> rw [ev]
  · exact h₁
  · exact h₂

abbrev Recs := Series RRec record (S:=S)
abbrev Atoms := Series RAtom atom (S:=S)
abbrev Factors := Series RPair pair (S:=S)

theorem records : Recs Request.input Request.width Request.rs := by
  refine ⟨fun r=>(parts r.room).2.trans (Nat.le_add_left _ _),Request.x,?_,fun r=>r.rep⟩
  exact fstFast (sndFast (sndFast (Fast.input (e:=Request.input))))

variable {rs : S→Records} {as : S→Word} {fs : S→SmallPart.Factors}

theorem word_bits (h : Recs e w rs) (z : Link RRec rs) :
    (walk atom z.a.2).bits ≤ Link.width w z :=
  (parts (h.each z)).2

theorem atoms (h : Recs e w rs) :
    Atoms (Link.input (R:=RRec) (xs:=rs) e) (Link.width w) (fun z=>z.a.2) := by
  refine ⟨word_bits h,_,sndFast Link.value,?_⟩
  intro z
  obtain ⟨u,v,e,_,hv⟩ := z.rep
  rw [e]
  exact hv

theorem mult (h : Recs e w rs) :
    Num (Link.input (R:=RRec) (xs:=rs) e) (Link.width w) (fun z=>z.a.1.2) := by
  refine ⟨Small.scale.mono fun z=>(Nat.le_succ _).trans (parts (h.each z)).1,?_⟩
  apply (sndFast (fstFast Link.value)).output_eq
  intro z
  obtain ⟨u,v,hz,⟨s,t,rfl,_,ht⟩,_⟩ := z.rep
  rw [hz]
  exact ht

theorem pairRead {a : S→ℕ×ℕ} (src : Fast e w x) (rep : ∀ s,RPair (a s) (x s))
    (size : ∀ s,(pair (a s)).bits ≤ w s) :
    Num e w (fun s=>(a s).1) ∧ Num e w (fun s=>(a s).2) := by
  refine ⟨⟨Small.scale.mono fun s=>(Nat.le_succ _).trans (parts (size s)).1,?_⟩,
    ⟨Small.scale.mono fun s=>(Nat.le_succ _).trans (parts (size s)).2,?_⟩⟩
  · apply (fstFast src).output_eq
    intro s
    obtain ⟨_,_,hz,h₁,_⟩ := rep s
    rw [hz]
    exact h₁
  · apply (sndFast src).output_eq
    intro s
    obtain ⟨_,_,hz,_,h₂⟩ := rep s
    rw [hz]
    exact h₂

theorem point (h : Atoms e w as) :
    Num (Link.input (R:=RAtom) (xs:=as) e) (Link.width w) (fun z=>z.a.point.1) ∧
    Num (Link.input (R:=RAtom) (xs:=as) e) (Link.width w) (fun z=>z.a.point.2) :=
  pairRead (a:=fun z=>z.a.point) (fstFast (sndFast Link.value)) (fun z=>z.rep.2.1)
    (fun z=>(parts (h.each z)).1)

theorem algebraic (h : Atoms e w as) :
    Factors (Link.input (R:=RAtom) (xs:=as) e) (Link.width w) (fun z=>z.a.algebraic) :=
  ⟨fun z=>(parts (parts (h.each z)).2).1,_,fstFast (sndFast (sndFast (sndFast Link.value))),
   fun z=>z.rep.2.2.2.1⟩

theorem rational (h : Atoms e w as) :
    Factors (Link.input (R:=RAtom) (xs:=as) e) (Link.width w) (fun z=>z.a.rational) :=
  ⟨fun z=>(parts (parts (h.each z)).2).2,_,fstFast (sndFast (sndFast Link.value)),
   fun z=>z.rep.2.2.1⟩

theorem factors (h : Factors e w fs) :
    Num (Link.input (R:=RPair) (xs:=fs) e) (Link.width w) (fun z=>z.a.1) ∧
    Num (Link.input (R:=RPair) (xs:=fs) e) (Link.width w) (fun z=>z.a.2) :=
  pairRead (a:=Link.a) Link.value (fun z=>z.rep) h.each

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.factors
