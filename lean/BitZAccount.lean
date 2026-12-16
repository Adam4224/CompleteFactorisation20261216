module

public import BitXHeapInvocation
public import BitZUnitEpoch

@[expose] public section

/-! A restart slot on physical RAM. A new attempt uses the smaller of
the two remaining counters. On failure it pays for one reset and keeps
exactly the unread bits. The paid and log fields are proof accounts. -/
namespace BitZSlot
open BitXHeap BitXStop BitXInterface BitEpochCostCutoff FairRestartDeadline
open PrintedDovetailRound (Factor)
set_option maxHeartbeats 2000000

variable {r l : ℕ}

def fee (r N j f : ℕ) := Q r N.size j.size f.size + D r (width N j f)

theorem fee_mono (r N j : ℕ) {b f : ℕ} (le : b ≤ f) :
    fee r N j b ≤ fee r N j f := by
  have h := Nat.size_le_size le
  unfold fee Q width D stepMax clearMax slotMax slot sweepMax scratch
  dsimp only
  gcongr

def segment (P : Program r l) (N j f b : ℕ) (w : Word) (m : RAM) :=
  runRAM P N j (min b f) w m

def root (P : Program r l) (N j f : ℕ) :=
  BitZUnit.simple (invocation P N j f)

def debit (P : Program r l) (N j f b : ℕ) (w : Word) :=
  (invocation P N j (min b f)).account w

structure Account (r N j f b : ℕ) (w : Word) (z : Bill (Factor N)) (a : Receipt) : Prop where
  result : a.result = z.result.map Subtype.val
  tail : a.tail = w.drop z.draws
  used : a.used = z.paid
  draws : a.log.draws = z.draws
  le : z.draws ≤ z.paid
  bound : z.paid ≤ b
  price : a.log.price r (width N j (min b f)) ≤ (z.paid+1)*fee r N j f

theorem account (P : Program r l) (N j f b : ℕ) (w : Word) (m : RAM) :
    Account r N j f b w (debit P N j f b w) (segment P N j f b w m) := by
  let z := debit P N j f b w
  let a := segment P N j f b w m
  have h := sound P N j (min b f) w m
  have eq : eraseBill z = a.bill := account_eq _ _ _ _ _ _
  have eq' : eraseBill z = run (step P) (min b f) (min b f) (start P N j) w :=
    eq.trans h.same
  have limit : z.draws ≤ z.paid ∧ z.paid ≤ min b f := by
    change (eraseBill z).draws ≤ (eraseBill z).paid ∧ (eraseBill z).paid ≤ min b f
    rw [eq',run_trace]
    exact within _ _
  refine ⟨congrArg Bill.result eq.symm,?_,congrArg Bill.paid eq.symm,
    congrArg Bill.draws eq.symm,limit.1,limit.2.trans (min_le_left _ _),?_⟩
  · have hz := h.tail
    rw [← eq'] at hz
    exact hz
  · have cost := h.price
    rw [← eq'] at cost
    refine cost.trans (le_trans ?_ (Nat.mul_le_mul_left (z.paid+1) (fee_mono r N j (min_le_right b f))))
    change _ + (1+z.paid)*D r (width N j (min b f)) ≤ _
    unfold fee
    rw [Nat.mul_add,Nat.add_comm 1]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) le_rfl

end BitZSlot
