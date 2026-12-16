module

public import BitYScreenReply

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
noncomputable def finishBody := YPrograms.code.BitLiteralWindowScan.finish.right.right.right.right.right.right
noncomputable def go := (((ltCode.app ((index 0).snd.fst.lam.app (index 2))).app ((index 0).snd.fst.lam.app (index 3))).branch ((T.tag 1).literal.mk (((T.tag 2).literal.mk T.nil.literal).mk T.nil.literal)) ((T.tag 2).literal.mk ((YPrograms.code.MainPrivateScreenScan.bumpLaunch.app (index 2)).mk ((index 1).mk (T.nil.literal.mk T.nil.literal)))))
noncomputable def finishEnv (p : Plan) (a : ℕ) (t u ρ : T) :=
  frameN finishBody [num p.N,num a,.nil,p.cap,t,u] ρ

def Plan.finalFee (p : Plan) := readyFee p.N.size+60*p.digits+1300

theorem finishing (pos : 0<p.N) (fit : a≤p.N) (f : Funded p c t)
    (s : State a) (state : StateR a s u) (ρ : T) :
    ∃ y K B, Within finishBody (finishEnv p a t u ρ) y K ∧ Exit p a c.rows y B ∧ K+B≤p.finalFee+p.budget c := by
  let e := finishEnv p a t u ρ
  have n := indexed 5 (x:=num p.N) (ρ:=e) rfl
  have x := indexed 4 (x:=num a) (ρ:=e) rfl
  have z := indexed 0 (x:=u) (ρ:=e) rfl
  have check := checked p.N s state le_rfl (Nat.size_le_size fit) e
  have flag := equality (Within.app (.app (.app .lam x .lam) n .lam) z check)
  by_cases h : ready p.N s=true
  · rw [h] at flag
    let q := T.pair .nil (.pair go e)
    have v := indexed 2 (x:=t) (ρ:=q) rfl
    have test := launch_cmp f v (indexed 3 (x:=p.cap) (ρ:=q) rfl)
    by_cases l : c.launches<p.caps.launches
    · rw [decide_eq_true l] at test
      have inc := bump_launch f v
      have up : Within go q (launchT (lifted t c.launches) u) (60*p.digits+400) :=
        (test.yes (.mk .literal (inc.mk ((indexed 1 (x:=u) (ρ:=q) rfl).mk (.mk .literal .literal))))).mono (by omega)
      have a := within_eval% finishBody at e using [flag,up]
      refine ⟨launchT (lifted t c.launches) u,_,_,a,.launch s (f.launch l) rfl state
        ((BitPrivateBandTest.ready_iff pos s).mp h),?_⟩
      rw [debit_launch _ _ l]
      unfold Plan.finalFee
      omega
    · rw [decide_eq_false l] at test
      have stop : Within go q (stopT (.pair (.tag 2) .nil)) (60*p.digits+400) :=
        (test.no (.mk .literal (.mk (.mk .literal .literal) .literal))).mono (by omega)
      have a := within_eval% finishBody at e using [flag,stop]
      exact ⟨_,_,_,a,.stop (.pair (.tag 2) .nil),by unfold Plan.finalFee; omega⟩
  · rw [show ready p.N s=false from Bool.eq_false_iff.mpr h] at flag
    have a := within_eval% finishBody at e using [flag]
    exact ⟨_,_,_,a,.discard f rfl,by unfold Plan.finalFee; omega⟩
end BitYScreen
#print axioms BitYScreen.finishing
