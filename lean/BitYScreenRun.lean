module

public import BitYScreenReport

@[expose] public section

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
open BitYPre (indexed add_apply lt_apply le_apply)
open MainPrivateScreenScan (bumpVisit bumpLaunch zeroCounts)
open MainPrivateScreenReports (launchable)
open BitPrivateBandTest (ready passes)
variable {p : Plan} {c : Counts} {x y z l g r e cap : T} {P B K m n : ℕ}

open MainPrivateScreenScan (printedOrder)
variable {js : List (Fin 5)}

theorem visits (f : Funded p c t) (ct : Within (index 3) ρ t 8)
    (j : Within (index 5) ρ (num i.val) 12) (cp : Within (index 12) ρ p.cap 26) :
    Within ((ltCode.app (((index 0).fst.lam.app (index 3)).app (index 5))).app
      (((index 0).fst.lam.app (index 12)).app (index 5))) ρ
       (.bit (decide (c.visits i<p.caps.visits i))) (counterPrice p.k p.N+38*p.digits+200) := by
  have q : Within ((index 0).fst.lam.app (index 3)) ρ t.left 13 := .app .lam ct Within.arg.fst
  have r : Within ((index 0).fst.lam.app (index 12)) ρ (visitCounter p.k p.N) 31 :=
    .app .lam cp Within.arg.fst
  have a := (f.visits i).run q j
  have b : Within (((index 0).fst.lam.app (index 12)).app (index 5)) ρ
      (num (p.caps.visits i)) (31+12+counterPrice p.k p.N+1) :=
    (visit_counter_call p.k p.N i).run r j
  exact (lt_apply a b).mono (by have := f.width i; omega)

theorem advance (pos : 0<p.N) (fit : a≤p.N) (gate : Gate p g)
    (run : Run p a js (stepContext p a g e) cap) (i : Fin 5) :
    Run p a (i::js) (stepContext p a g e) cap := by
  intro c t u f s state bits
  let q := nextEnv i js (stepContext p a g e) cap t u (.bits bits)
  have idx := indexed 5 (ρ:=q) (x:=num i.val) rfl
  have h := visits (i:=i) f (indexed 3 (ρ:=q) rfl) idx (indexed 12 rfl)
  by_cases room : c.visits i<p.caps.visits i
  · rw [decide_eq_true room] at h
    obtain ⟨y,K,B,act,j,L⟩ := read pos fit f room s state gate run bits
    have paid : Paid p a c.rows front q
        (p.fee js.length+p.budget c+afterFee p+counterPrice p.k p.N+38*p.digits+900) :=
      ⟨_,_,_,h.yes act,j,by omega⟩
    apply (next_step paid).mono
    unfold Plan.fee Plan.visitFee afterFee
    rw [List.length_cons,Nat.succ_mul js.length]
    omega
  · rw [decide_eq_false room] at h
    have no := within_eval% front at q using [h]
    let reason := T.pair (.tag 1) (.pair (num i.val) .nil)
    have paid : Paid p a c.rows front q (counterPrice p.k p.N+38*p.digits+500) :=
      ⟨answerT (stopT reason) bits,_,0,no,Or.inr ⟨_,bits,rfl,.stop reason⟩,by omega⟩
    apply (next_step paid).mono
    unfold Plan.fee Plan.visitFee
    rw [List.length_cons,Nat.succ_mul js.length]
    omega

theorem run (pos : 0<p.N) (fit : a≤p.N) (gate : Gate p g)
    (e cap : T) (js : List (Fin 5)) :
    Run p a js (stepContext p a g e) cap := by
  induction js with
  | nil =>
    intro c t u f s state bits
    exact (end_step pos fit f s state g e cap bits).mono (by simp [Plan.fee]; omega)
  | cons i js ih => exact advance pos fit gate ih i

end BitYScreen
#print axioms BitYScreen.run
