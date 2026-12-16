module

public import BitYVisitUpdate
public import BitYPrivateEpochRate
public import BitYPrivateInitRate
public import BitYScreenState

@[expose] public section

/-! Charge each visit at the moment it is entered. A launch is
reserved even when its reader returns no further suffix. -/
noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}

open BitPrivateScreenEpoch (reserve)
open MainPrivateScreenScan (zeroCounts bumpVisit bumpLaunch bumpRow)
open BitSeedSelection.IntegerSchedule (mainTime)

structure Plan where
  k : ℕ
  N : ℕ
  cols : ℕ
  d : ℕ
  launch : ℕ

def Plan.caps (p : Plan) := BitPrivateInitializedSlot.caps p.k p.N p.cols
def Plan.gate (p : Plan) := gateFee p.d p.k p.N
def Plan.budget (p : Plan) := joinedReserve p.caps p.gate p.launch
def Plan.init (p : Plan) := p.budget zeroCounts
def Plan.cap (p : Plan) := capTree p.k p.N p.cols
def Plan.digits (p : Plan) := 4*mainTime p.N+1

structure Funded (p : Plan) (c : Counts) (t : T) : Prop where
  legal : joinedInvariant p.caps c
  visits : BitYVisit.Reads c.visits t.left 40
  launches : t.right.left=num c.launches
  rows : t.right.right.left=num c.rows

variable {p : Plan} {c : Counts}
def credit (p : Plan) (t : T) (B : ℕ) := ∃ c, Funded p c t ∧ B=p.budget c

theorem Funded.width (h : Funded p c t) (i : Fin 5) : (c.visits i).size≤p.digits :=
  (Nat.size_le_size (h.legal.1 i)).trans (private_counter_size_le p.k p.N ⟨i.val,by omega⟩)

theorem Funded.launch_width (h : Funded p c t) : c.launches.size≤p.digits :=
  (Nat.size_le_size h.legal.2).trans (private_counter_size_le p.k p.N 5)

theorem Funded.visit (h : Funded p c t) (room : c.visits i < p.caps.visits i) :
    Funded p (bumpVisit c i) (BitYVisit.updated c i t) := by
  refine ⟨⟨?_,h.legal.2⟩,BitYVisit.read _,h.launches,h.rows⟩
  intro j
  by_cases e : j=i
  · subst j
    simpa only [bumpVisit,Function.update_self] using (show c.visits i+1≤p.caps.visits i from room)
  · simpa only [bumpVisit,Function.update_of_ne e] using h.legal.1 j

theorem debit_visit (p : Plan) (c : Counts) (room : c.visits i < p.caps.visits i) :
    p.gate i+p.budget (bumpVisit c i)=p.budget c := by
  unfold Plan.budget joinedReserve reserve
  have add : p.gate i = ∑ j : Fin 5, if j=i then p.gate j else 0 := by simp
  rw [←add_assoc,add]
  apply congrArg (· + (p.caps.launches-c.launches)*p.launch)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j=i
  · subst j
    simp only [ite_true,bumpVisit,Function.update_self]
    rw [←one_add_mul]
    congr 1
    omega
  · simp [e,Ne.symm e,bumpVisit]

def lifted (t : T) (n : ℕ) := T.pair t.left (.pair (num (n+1)) (.pair t.right.right.left .nil))

theorem Funded.launch (h : Funded p c t) (room : c.launches < p.caps.launches) :
    Funded p (bumpLaunch c) (lifted t c.launches) :=
  ⟨⟨h.legal.1,room⟩,h.visits,rfl,h.rows⟩

theorem debit_launch (p : Plan) (c : Counts) (room : c.launches < p.caps.launches) :
    p.launch+p.budget (bumpLaunch c)=p.budget c := by
  have u : reserve p.caps (bumpLaunch c) p.gate = reserve p.caps c p.gate := rfl
  unfold Plan.budget joinedReserve
  rw [u]
  change p.launch+(_+(p.caps.launches-(c.launches+1))*p.launch)=_
  have eq : p.caps.launches-c.launches = p.caps.launches-(c.launches+1)+1 := by omega
  rw [eq,Nat.succ_mul]
  omega

end BitYScreen
#print axioms BitYScreen.debit_visit
