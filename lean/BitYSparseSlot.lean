module

public import BitYSparseQueue

@[expose] public section

/-! Every retained private record came from a completed prime descent.
The outer factors have product bounded by the actual norm guard.
The screen count changes by exactly one on a retained reply. -/
namespace BitYSparse
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
open BitDirectPrivateSlots (Trial Gates primes screens)
open PrivateWordProduct (Records)
open PrivateFactorSearchLoop (consReturned)
open BitPrivateSlotInput (slotInput sourceInput)
open BitPrivateRowVerify (verify)
open MainInternalChildLoop (Outcome)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 17000

variable {N : ℕ}

def Origin (single : Trial N) (rs : Records) : Prop :=
  (∀ pe∈rs.map Prod.fst,pe.1.Prime ∧ 0<pe.2) ∧ SmallPart.value (rs.map Prod.fst) ≤ N ∧
  ∀ r∈rs, ∃ x y : List Bool, single r.1.1 x=some (.row r.2,y)

theorem primes_origin (single : Trial N) (fs : SmallPart.Factors) (bits tail : List Bool)
    (rs : Records) (hit : primes single fs bits=some (.row rs,tail)) :
    rs.map Prod.fst = fs ∧ ∀ r∈rs, ∃ x y : List Bool, single r.1.1 x=some (.row r.2,y) := by
  induction fs generalizing bits rs with
  | nil =>
    simp [primes] at hit
    rw [hit.1]
    simp
  | cons pe ps ih =>
    rw [primes] at hit
    rcases first : single pe.1 bits with _|⟨_|w|⟨d,h⟩,rest⟩
    · simp [first] at hit
    · simp [first] at hit
    case some.factor => simp [first] at hit
    rcases next : primes single ps rest with _|⟨_|more|⟨d,h⟩,last⟩
      <;> simp [first,next,consReturned] at hit
    obtain ⟨rfl,rfl⟩ := hit
    obtain ⟨cnt,seen⟩ := ih rest more next
    refine ⟨by simp [cnt],?_⟩
    intro z mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨bits,rest,first⟩
    · exact seen z later

def Counter {a : ℕ} (c : Counts) : ScanResult N a → Prop
  | .discarded z | .launch z _ _ => z.rows=c.rows
  | .stopped _ => True

theorem screen_counter {a : ℕ} (caps : Caps) (gate : Gates N) (js : List (Fin 5))
    (c : Counts) (st : State a) (bits tail : List Bool) (reply : ScanResult N a)
    (hit : screens caps gate js c st bits=some (reply,tail)) : Counter c reply := by
  induction js generalizing c st bits with
  | nil =>
    simp only [screens,Option.some.injEq,Prod.mk.injEq] at hit
    rw [←hit.1]
    unfold ReachedFiveScreenScan.finish
    split_ifs <;> first | rfl | trivial
  | cons i js ih =>
    rw [screens] at hit
    split at hit
    · rcases got : gate i st.remaining st.remaining_pos bits with _|⟨r,rest⟩
      · simp [got] at hit
      simp only [got,Option.bind_some] at hit
      split at hit
      · have h := ih _ _ _ hit
        cases reply <;> exact h
      · simp only [Option.some.injEq,Prod.mk.injEq] at hit
        rw [←hit.1]; rfl
    · simp only [Option.some.injEq,Prod.mk.injEq] at hit
      rw [←hit.1]; trivial

def Reply (single : Trial N) (used : Counts) : SlotReply N Records → Prop
  | .discarded c => c.rows=used.rows
  | .retained c rs => c.rows=used.rows+1 ∧ Origin single rs
  | .halted _ => True

theorem verified {a : ℕ} (Q r : ℕ) (single : Trial N) (st : State a) (hn : a≤N)
    (ready : launchable N st) (c used : Counts) (rows : c.rows=used.rows)
    (bits tail : List Bool) (reply : SlotReply N Records)
    (hit : sourceInput Q r single a st.factors c bits=some (reply,tail)) :
    Reply single used reply := by
  unfold sourceInput at hit
  rcases got : primes single st.factors bits with _|⟨_|rs|⟨d,h⟩,rest⟩
  · simp [got] at hit
  · simp only [got,Option.map_some,verify,Option.some.injEq,Prod.mk.injEq] at hit
    rw [←hit.1]; exact rows
  · obtain ⟨eq,seen⟩ := primes_origin single _ _ _ _ got
    simp only [got,Option.map_some,verify,Option.some.injEq,Prod.mk.injEq] at hit
    rw [←hit.1]
    split
    · refine ⟨congrArg Nat.succ rows,?_,?_,seen⟩
      · rw [eq]; exact st.valid
      · rw [eq,ready.1]; exact hn
    · exact rows
  · simp only [got,Option.map_some,verify,Option.some.injEq,Prod.mk.injEq] at hit
    rw [←hit.1]; trivial

theorem slot_reply (pn : 0<N) (caps : Caps) (gate : Gates N) (Q r : ℕ) (single : Trial N)
    (used : Counts) (a : ℕ) (bits tail : List Bool) (reply : SlotReply N Records)
    (hit : slotInput pn caps gate (sourceInput Q r single) used a bits=some (reply,tail)) :
    Reply single used reply := by
  rw [BitPrivateSlotInput.slot_input,BitDirectPrivateSlots.slotInput] at hit
  by_cases cop : a.Coprime N
  · rw [ite_eq_left cop] at hit
    by_cases pos : 0<a
    · rw [dite_eq_left pos] at hit
      rcases got : screens caps gate printedOrder used (initial a pos) bits with _|⟨z,rest⟩
      · simp [got] at hit
      have hs := screen_counter _ _ _ _ _ _ _ _ got
      simp only [got,Option.bind_some] at hit
      cases z with
      | discarded c =>
        simp only [Option.some.injEq,Prod.mk.injEq] at hit
        rw [←hit.1]; exact hs
      | stopped reason =>
        simp only [Option.some.injEq,Prod.mk.injEq] at hit
        rw [←hit.1]; trivial
      | launch c st ready =>
        by_cases hn : a≤N
        · simp only [ite_eq_left hn] at hit
          exact verified Q r single st hn ready c used hs rest tail reply hit
        · simp only [ite_eq_right hn,Option.some.injEq,Prod.mk.injEq] at hit
          rw [←hit.1]; exact hs
    · simp only [dite_eq_right pos,Option.some.injEq,Prod.mk.injEq] at hit
      rw [←hit.1]; trivial
  · simp only [ite_eq_right cop,Option.some.injEq,Prod.mk.injEq] at hit
    rw [←hit.1]; trivial

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.slot_reply
