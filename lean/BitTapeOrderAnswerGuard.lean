module

public import BitTapeOrderAnswerPost
public import BitTapeOrderGuard

@[expose] public section

/-! Short-circuiting guards. Unit inverses are saved immediately for
the last two modular products. No search is performed on either
nonunit exit. -/
namespace BitTape.Order.Answer
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord)
open BitPublicOrderClock BitPublicLiftClock BitPublicModularClock
open MainInternalChildLoop (Outcome)
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term bank Port)
open BitTape.Order.Lift (Slot Mem put call store tick lit literal tick_run cp cp_run mv mv_run erase)
open BitTape.Order.Height (nat)
open BitTape.Order.Evaluate (enc)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {N : ℕ} [NeZero N]


def guarded (i j : Slot) (P : Block Slot) :=
  (call Guard.block i 0 5).seq (branch unit ((mv 5 j).seq P))

def checkFee (N : ℕ) := 1100*(N.size+1)^3+30

theorem guarded_exec (A : ℕ) (x : ZMod N) (big : 1<N)
    (i j : Slot) (s : Mem) (child : Run (Outcome N (ZMod N)))
    {P : Block Slot} {K B : ℕ}
    (body : Done P (put s j (enc x⁻¹)) (result child.1) (K*child.2+B))
    (apart : Lift.Apart i 0 5 := by decide) (gt : 5<j.val := by decide)
    (e : s 0=nat N := by rfl) (f : s i=enc x := by rfl)
    (g : s 5=[] := by rfl) (u : s j=[] := by rfl) (c : s 31=[] := by rfl) :
    Done (guarded i j P) s (result (guardRun A x (fun _=>child)).1)
      (K*(guardRun A x (fun _=>child)).2+(B+checkFee N)) := by
  have step := store (Guard.exec big (ZMod.val_lt x)) i 0 5 s apart f e g
  have ret (v : L) (a : Slot) (t : a.val<5) : put s 5 v a=s a := by
    rcases low a t with rfl|rfl|rfl|rfl|rfl <;> rfl
  simp only [guardRun,NativePrimeInstructionClock.gcd_value]
  by_cases q : x.val.gcd N=1
  · rw [Guard.result,ite_eq_left q,ZMod.natCast_zmod_val] at step
    simp only [ite_eq_left q]
    let t := put s 5 (enc x⁻¹)
    have gt' : j ≠ 5 := by intro r;subst j;contradiction
    have a := mv_run 5 j t (enc x⁻¹) gt'.symm rfl (by simp [t,put,gt',u])
    have eq : put t 5 []=s := by
      funext k;by_cases h : k=5 <;> simp [h,put,t,g]
    rw [eq] at a
    have body' := Done.seq a body (by
      intro b h
      have ne : b ≠ j := by intro r;subst b;omega
      simp [put,ne];exact (ret _ b h).symm)
    have hit := Done.yes unit (m:=t) rfl body' c
    apply (Done.seq step hit (ret _)).mono
    have len := Evaluate.len x⁻¹
    have le : N.size+1≤(N.size+1)^3 := Nat.le_self_pow (by decide) _
    unfold checkFee
    rw [Nat.mul_add K]
    omega
  · simp only [ite_eq_right q]
    rw [Guard.result,ite_eq_right q] at step
    by_cases d : x.val.gcd N=N
    · rw [ite_eq_left d] at step
      have miss : ¬(1<x.val.gcd N ∧ x.val.gcd N<N ∧ x.val.gcd N∣N) := by omega
      rw [dite_eq_right miss]
      have skip := Done.no (m:=put s 5 []) unit rfl ((mv 5 j).seq P) c rfl
      apply (Done.seq step skip (ret _)).mono
      unfold checkFee;omega
    · rw [ite_eq_right d] at step
      have proper := (Guard.proper_iff (a:=x.val) big).mp ⟨q,d⟩
      rw [dite_eq_left proper]
      have skip := Done.no (m:=put s 5 (.mark::nat (x.val.gcd N))) unit rfl ((mv 5 j).seq P) c rfl
      apply (Done.seq step skip (ret _)).mono
      unfold checkFee;omega

end BitTape.Order.Answer
#print axioms BitTape.Order.Answer.guarded_exec
