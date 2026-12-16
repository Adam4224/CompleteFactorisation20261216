module

public import BitYFlagData

@[expose] public section

/-! Finiteness of the catalogue gives a finite price for any represented
family. The growth estimate will take the actual access prices separately. -/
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

open BitYFamily (slot)
open BitYSetup.Field.Guard (read)
variable {N k K L : ℕ} {F : Family N k} {j : FieldSlot k} {f : T}

theorem Slot.weaken (a : Slot F j f K) (h : K≤L) : Nonempty (Slot F j f L) :=
  ⟨⟨a.u,a.g,a.p,a.level.mono h,a.proposal.mono h,a.correct,a.bad.mono h,
    a.count.mono h,a.probes.mono h,fun i=>(a.query i).mono h,a.spec,fun i=>(a.request i).mono h,
    a.Q.trans h,a.r.trans h,a.len.trans h,fun i=>(a.base i).trans h,fun i=>(a.tape i).trans h⟩⟩

theorem slot_ok (j : FieldSlot k) : RO (RF k) j (slot j) := by
  cases j with
  | none => rfl
  | some i => exact ⟨_,rfl,rfl⟩

theorem tape_bound (xs : List (Option ℤ)) : ∃ n, ∀ i,(read xs i).natAbs.size≤n := by
  induction xs with
  | nil => exact ⟨0,fun i=>by simp [BitYSetup.Field.Guard.read]⟩
  | cons a xs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨(a.getD 0).natAbs.size+n,?_⟩
    rintro (_|i)
    · exact Nat.le_add_right _ _
    · exact (h i).trans (Nat.le_add_left _ _)

theorem have_slot (h : RFamily N k F f) (j : FieldSlot k) : ∃ K,Nonempty (Slot F j f K) := by
  obtain ⟨d,o,b,y,p,_⟩ := h
  obtain ⟨_,ed,rfl⟩ := d j _ (slot_ok j)
  obtain ⟨u,eo,hu⟩ := o j _ (slot_ok j)
  obtain ⟨_,eb,rfl⟩ := b j _ (slot_ok j)
  obtain ⟨_,ey,rfl⟩ := y j _ (slot_ok j)
  obtain ⟨g,eg,hg⟩ := p j _ (slot_ok j)
  obtain ⟨D,hd⟩ := BitYBird.call_exists ed
  obtain ⟨O,ho⟩ := BitYBird.call_exists eo
  obtain ⟨B,hb⟩ := BitYBird.call_exists eb
  obtain ⟨Y,hy⟩ := BitYBird.call_exists ey
  obtain ⟨G,hg'⟩ := BitYBird.call_exists eg
  obtain ⟨A,ha⟩ := BitYMetadata.oracle hu.2.2.1
  let P := F.proposal j
  let V := fun i=>(P.base i).natAbs.size
  obtain ⟨T',ht⟩ := tape_bound P.tape
  have q (i : Fin (F.probeCount j)) : ∃ z c,Call g (num i.val) z c ∧
      RProbe P (F.probes j i) z := by
    obtain ⟨z,e,a⟩ := hg i _ rfl
    obtain ⟨c,hc⟩ := BitYBird.call_exists e
    exact ⟨z,c,hc,a⟩
  choose z c hc using q
  let K := D+O+B+Y+G+A+P.Q.size+P.r.size+P.tape.length+T'+Finset.univ.sup c+Finset.univ.sup V
  refine ⟨K,⟨⟨u,g,z,hd.mono ?_,ho.mono ?_,hu,hb.mono ?_,hy.mono ?_,hg'.mono ?_,?_,
    fun i=>(hc i).2,fun i=>(ha i).mono ?_,?_,?_,?_,?_,fun i=>(ht i).trans ?_⟩⟩⟩
  all_goals try intro i
  all_goals try exact (hc i).1.mono ((Finset.le_sup (f:=c) (Finset.mem_univ i)).trans (by unfold K; omega))
  all_goals try exact (Finset.le_sup (f:=V) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  all_goals unfold K P; omega

theorem ready (h : RFamily N k F f) : ∃ K,Ready F f K := by
  choose c h using have_slot h
  exact ⟨Finset.univ.sup c,fun j=>(h j).elim fun a=>a.weaken (Finset.le_sup (f:=c) (Finset.mem_univ j))⟩

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.ready
