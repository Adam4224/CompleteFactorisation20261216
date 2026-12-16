module

public import BitZClockExit
public import BitXHeapRun

@[expose] public section

/-! Physical execution of the prefix. The binary countdown is an upper
bound. No fair input port is connected to the generator. -/
namespace BitZClock
open BitXHeap BitXHeap.Tree BitXCode
open BitYBatch (program labels oldPc)
set_option maxHeartbeats 2000000
local infixr:65 " ;; " => Traffic.seq

variable {p : T} {w N f i : ℕ} {s t : State 32 (labels p)} {u : Physical 32 (labels p)}

def untilExit (p : T) (w : ℕ) (fuel : Word) (u : Physical 32 (labels p)) :
    Physical 32 (labels p) × Traffic :=
  if u.pc = oldPc p 36 then (u,check w)
  else if _h : isZero fuel then (u,check w)
  else match next w (program p) u with
    | .work _ v =>
      let a := untilExit p w (dec fuel) v
      (a.1,check w ;; body w u ((program p).code u.pc) ;; a.2)
    | _ => (u,check w)
termination_by value fuel
decreasing_by exact dec_lt _ _h

theorem prefix_sim (run : Steps (program p) i s t) (atExit : t.pc = oldPc p 36)
    (sim : Sim w s u) (ok : Valid s N) (room : s.top + f < 2^w) (input : N.size < 2^w)
    (enough : i ≤ f) :
    let a := untilExit p w (encode w f) u
    Sim w t a.1 ∧ Valid t N ∧ t.top ≤ s.top+i ∧ a.2.draws = 0 ∧
      a.2.price 32 w ≤ (i+1)*stepMax 32 w := by
  induction run generalizing f u with
  | refl s =>
    have pc : u.pc = oldPc p 36 := by rw [sim.2]; exact atExit
    rw [untilExit,ite_eq_left pc]
    exact ⟨sim,ok,le_rfl,check_draws _,by
      simp only [Nat.zero_add,Nat.one_mul]; exact
        (check_le 32 w).trans (Nat.le_add_right _ (2*slotMax 32 w+1))⟩
  | @cons s v t n e tail ih =>
    have ne : u.pc ≠ oldPc p 36 := by rw [sim.2]; exact before tail e atExit
    cases f with
    | zero => omega
    | succ f =>
      have stepSim := sim.step ok (by omega) input (program p)
      have good := ok.step (program p)
      rw [e] at good stepSim
      change Progress N s.top v at good
      rw [untilExit,ite_eq_right ne,dite_eq_right (mt (zero_encode (by omega : f+1 < 2^w)).mp (Nat.succ_ne_zero _))]
      cases ev : next w (program p) u <;> rw [ev] at stepSim
      · contradiction
      · rename_i cost a
        have ih' := ih atExit (f:=f) (u:=a) stepSim good.1 (by have := good.2; omega) (by omega)
        obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ih'
        rw [dec_encode (by omega : f+1 < 2^w)]
        refine ⟨h₁,h₂,by have := good.2; omega,?_,?_⟩
        · simp only [Traffic.draws,check_draws,body_draws,h₄,Nat.add_zero]
        · simp only [Traffic.price]
          have base : (check w).price 32 w +
              (body w u ((program p).code u.pc)).price 32 w ≤ stepMax 32 w :=
            Nat.add_le_add (check_le _ _) ((body_le sim _).trans (Nat.le_succ _))
          rw [Nat.succ_mul]
          omega
      · contradiction

end BitZClock
