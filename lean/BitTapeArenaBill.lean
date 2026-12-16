module

public import BitTapeArenaMeter
public import BitXStop

@[expose] public section

namespace BitTape.Arena.Meter
open BitXHeap (Program)
open BitXStop (bill)
open BitEpochCostCutoff (run)
variable {r l : ℕ} {P : Program r l} {s : BitXHeap.State r l}
set_option maxHeartbeats 2400000

def End (P : Program r l) (s : BitXHeap.State r l) (f : ℕ) (z : Option ℕ) :=
  ∃ b : Bool, (endBit (P.code s.pc)=some b ∨
    (endBit (P.code s.pc)=none ∧ f=0 ∧ b=false)) ∧ z=(if b then s.out.finish s.input else none)

theorem immediate (P : Program r l) (s : BitXHeap.State r l) (w : List Bool) :
    let b := bill (BitXHeap.step P) s 0 w
    b.paid=0 ∧ b.draws=0 ∧ End P s 0 b.result := by
  dsimp only [bill,run,BitXHeap.step,End]
  cases eq : P.code s.pc
  case answer => exact ⟨rfl,rfl,true,.inl rfl,rfl⟩
  case fail => exact ⟨rfl,rfl,false,.inl rfl,rfl⟩
  all_goals exact ⟨rfl,rfl,false,.inr ⟨rfl,rfl,rfl⟩,rfl⟩

theorem walk_bill (P : Program r l) (s : BitXHeap.State r l)
    (f : ℕ) (w : List Bool) (room : f≤w.length) :
    let b := bill (BitXHeap.step P) s f w
    ∃ t z, b.paid+z=f ∧ Walk P s t (w.take b.draws) b.paid ∧ End P t z b.result := by
  induction f generalizing s w with
  | zero =>
    obtain ⟨p,d,h⟩ := immediate P s w
    refine ⟨s,0,by rw [p],?_,h⟩
    rw [d,p,List.take_zero]; exact .refl _
  | succ f ih =>
    have u := BitXHeap.step_unit P s
    cases e : BitXHeap.step P s with
    | halt z =>
      simp only [bill,run,e]
      refine ⟨s,f+1,by omega,.refl _,?_⟩
      unfold End
      unfold BitXHeap.step at e
      cases eq : P.code s.pc <;> rw [eq] at e <;> cases e
      · exact ⟨false,.inl rfl,rfl⟩
      · exact ⟨true,.inl rfl,rfl⟩
    | work a t =>
      simp only [e] at u
      subst a
      obtain ⟨v,z,c,h,d⟩ := ih t w (by omega)
      simp only [bill,run,e,Nat.zero_add,Nat.succ_le_succ_iff,Nat.zero_le,ite_true,Nat.succ_sub_one]
      rw [Nat.one_add]
      exact ⟨v,z,by unfold bill at c; omega,.work e h,d⟩
    | fair a t y =>
      simp only [e] at u
      subst a
      cases w with
      | nil => simp at room
      | cons b w =>
        obtain ⟨v,z,c,h,d⟩ := ih (if b then y else t) w (by simpa using room)
        simp only [bill,run,e,Nat.zero_add,Nat.succ_le_succ_iff,Nat.zero_le,ite_true,
          Nat.succ_sub_one,Nat.one_add,List.take_succ_cons]
        exact ⟨v,z,by unfold bill at c; omega,.draw e b h,d⟩

end BitTape.Arena.Meter
#print axioms BitTape.Arena.Meter.walk_bill
