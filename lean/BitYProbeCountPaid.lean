module

public import BitYProbeCountOrdered

@[expose] public section

namespace BitYProbeCount.Ticket
open BitXCode BitYCost BitYFeasible
open NativePrimeInstructionClock (meteredTest test_value bitClock bitClock_bound)
open NativeLiteralPrimeTest (constant)
open BitProbeDensePaid (width paid unitCost)
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable (s : Ticket)
def fee := unitCost s.A (width s.F) s.X s.d s.b
def primeTest := (meteredTest constant s.p).1
def charge := bitClock constant s.p
def paidResult := paid s.F s.X s.d s.b s.correct s.A s.guard s.tape
def output := T.pair (maybe s.repr s.paidResult.1) (num s.paidResult.2)

theorem padded : Num input scale fee :=
  ((Num.const 64).mul ((((((source.2.2.2.1.add form.width).add window.size).add deg).add
    trials.size).add (.const 2)).power 2)).power 2

theorem prime_run : Fast input scale (fun s => .bit s.primeTest) ∧ Num input scale charge := by
  have h := metered (Num.const constant) (.const constant) candidate
  unfold encodeTest at h
  have bound : Small scale (fun s => (meteredTest constant s.p).2) := by
    have lim := (Small.const (w:=scale) (128*(constant+1)*(8+constant.size)^2)).mul
      ((sizeP.add (.const 1)).pow 8)
    apply lim.mono
    intro u
    apply le_trans _ (bitClock_bound constant u.p)
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have t := Num.of_small bound h.right
  exact ⟨h.left,t.mul ((((Num.const 8).mul (candidate.size.add (.const 1))).add
    (.const constant.size)).power 2)⟩

theorem test_ok : s.primeTest=true ↔ s.p.Prime := by
  unfold primeTest
  rw [test_value]
  exact s.correct s.p

theorem no (h : s.primeTest=false) :
    s.output = .pair .nil (num (s.charge+32*(s.d+1)*s.fee)) := by
  unfold output paidResult paid
  dsimp only
  split
  · rename_i yes
    exact (Bool.false_ne_true (h.symm.trans yes)).elim
  · rfl

theorem yes (v : Prime) :
    v.val.output = .pair v.tag (num (v.val.charge+(v.outcome.2+32*(v.val.d+1))*v.val.fee)) := by
  unfold output paidResult paid
  dsimp only
  split
  · rfl
  · rename_i miss
    exact (miss ((test_ok v.val).mpr v.property)).elim

theorem run : Fast input scale output := by
  have constantFee := (Num.const 32).mul (deg.add (.const 1))
  apply Fast.split prime_run.1
  · let U := {s : Ticket // s.primeTest=true}
    let r := fun u : U => u.val
    let v := fun u : U => (⟨u.val,(test_ok u.val).mp u.property⟩ : Prime)
    let src := fun u : U => input u.val
    have h : Fast src (fun u => scale u.val) src := .input
    have bill := (prime_run.2.bind r h).add (((Prime.selected.2.bind v h).add
      (constantFee.bind r h)).mul (padded.bind r h))
    exact ((Prime.selected.1.pull v).pair bill.fast).output_eq (fun u => (yes (v u)).symm)
  · let r := fun u : {s : Ticket // s.primeTest=false} => u.val
    have bill := prime_run.2.add (constantFee.mul padded)
    exact (((Fast.const .nil).pair bill.fast).pull r).output_eq
      (fun u => (no (r u) u.property).symm)

theorem uniform : ∃ p : T, ∃ m : ℕ, ∀ s c,
    Within p (.pair (input s) c) (output s) ((scale s+2)^m) := by
  obtain ⟨p,_,⟨m,h⟩,r⟩ := run
  exact ⟨p,m,fun s c => (r s c).mono (h s)⟩

end BitYProbeCount.Ticket
#print axioms BitYProbeCount.Ticket.uniform
