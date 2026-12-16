module

public import BitYScreenFinish
public import BitYDelayCost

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
open BitYDelayed (delay tail)
open BitYDelayCost (Prepare)
variable {js : List (Fin 5)} {bits : List Bool}

def ids : List (Fin 5) → T
  | [] => .nil
  | i::is => .pair (num i.val) (ids is)

def link (x h e : T) := T.pair x (.pair h e)
noncomputable def stepBody := YPrograms.code.BitLiteralWindowScan.run._f.right.right.right.right.right.right.right.right.right.right
noncomputable def endBody := ((T.arg.mk T.nil.literal).lam.app ((pairCode.app ((((((YPrograms.code.BitLiteralWindowScan.finish.app (index 13)).app (index 12)).app T.nil.literal).app (index 10)).app (index 3)).app (index 2))).app (index 1)))
noncomputable def front := (((ltCode.app (((index 0).fst.lam.app (index 3)).app (index 5))).app (((index 0).fst.lam.app (index 12)).app (index 5))).branch ((T.arg.mk T.nil.literal).lam.app ((pairCode.app ((T.tag 1).literal.mk (((T.tag 1).literal.mk ((index 5).mk T.nil.literal)).mk T.nil.literal))).app (index 1))) ((((((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index 2)).lam.lam.lam.app (index 3)).app ((index 1).app (index 2))).app (((index 1).app (index 0)).app (index 3)).lam).lam.lam.lam.lam.app (index 1)).app (index 0)).app T.nil.literal.lam).app ((index 0).app (index 1)).lam.lam).lam.lam.app (((((index 11).app (index 5)).app ((index 0).snd.fst.lam.app (index 2))).app T.nil.literal).app (index 1))).app (((((YPrograms.code.instDecidableEqBool.app ((((YPrograms.code.BitPrivateBandTest.passes.app (index 17)).app (index 18)).app (index 8)).app (index 1))).app (T.bit true).literal).branch ((T.arg.mk T.nil.literal).lam.app ((pairCode.app ((T.tag 0).literal.mk ((index 0).mk T.nil.literal))).app (T.arg.snd.lam.app (index 2)))) (((((T.arg.app T.nil.literal).lam.app (index 3)).app (index 0)).app (index 1)).app (T.arg.snd.lam.app (index 2)))).lam.app ((YPrograms.code.MainPrivateScreenScan.bumpVisit.app (index 5)).app (index 7))).lam.app ((((((YPrograms.code.BitLiteralWindowScan.update.app (index 16)).app (index 15)).app T.nil.literal).app (index 6)).app (index 3)).app (T.arg.fst.lam.app (index 0)))).lam))

noncomputable def stepContext (p : Plan) (a : ℕ) (g e : T) :=
  frameN (lamN 5 stepBody) [num p.N,num a,.nil,p.cap,g] e
noncomputable def worker (ρ : T) := T.pair (lamN 4 stepBody) ρ
noncomputable def prev (js : List (Fin 5)) (ρ cap : T) :=
  delay tail (ids js) (worker ρ) cap
noncomputable def prior : List (Fin 5) → T → T → T
  | [],_,_ => .nil
  | _::is,r,cap => prev is r cap

theorem arranged (js : List (Fin 5)) (ρ cap : T) :
    Prepare tail (ids js) (worker ρ) cap (prior js ρ cap) 16 := by
  cases js with
  | nil => exact fun x => (BitYDelayCost.stop tail (worker ρ) cap x).mono (by decide)
  | cons i is => exact BitYDelayCost.list _ _ _ _

noncomputable def env (js : List (Fin 5)) (ρ cap t u w : T) :=
  frameN stepBody [ids js,prior js ρ cap,t,u,w] ρ

noncomputable def nextEnv (i : Fin 5) (js : List (Fin 5)) (ρ cap t u w : T) :=
  frameN front [num i.val,ids js,t,u,w,prev js ρ cap] (env (i::js) ρ cap t u w)

theorem end_step (pos : 0<p.N) (fit : a≤p.N) (f : Funded p c t)
    (s : State a) (state : StateR a s u) (g e cap : T) (bits : List Bool) :
    Paid p a c.rows stepBody (env [] (stepContext p a g e) cap t u (.bits bits))
      (p.finalFee+p.budget c+900) := by
  let r := stepContext p a g e
  let z := env [] r cap t u (.bits bits)
  let q := frameN endBody [t,u,.bits bits,.nil] z
  obtain ⟨y,K,B,h,exit,pay⟩ := finishing pos fit f s state q
  have m := indexed 13 (x:=num p.N) (ρ:=q) rfl
  have v := indexed 12 (x:=num a) (ρ:=q) rfl
  have cc := indexed 10 (x:=p.cap) (ρ:=q) rfl
  have x := indexed 3 (x:=t) (ρ:=q) rfl
  have st := indexed 2 (x:=u) (ρ:=q) rfl
  have j := Within.app (.app (.app (.app (.app (.app .lam m .lam) v .lam) .literal .lam) cc .lam) x .lam) st h
  have last : Within endBody q (answerT y bits) (K+200) := by
    have tape := indexed 1 (ρ:=q) (x:=T.bits bits) rfl
    exact (Within.app .lam (.app (.app .lam j .lam) tape (.mk Within.outer.left .arg))
      (.mk .arg .literal)).mono (by omega)
  have total := within_eval% stepBody at z using [last]
  exact ⟨answerT y bits,_,_,total,Or.inr ⟨y,bits,rfl,exit⟩,by omega⟩

theorem next_step (h : Paid p a n front (nextEnv i js ρ cap t u v) K) :
    Paid p a n stepBody (env (i::js) ρ cap t u v) (K+700) := by
  obtain ⟨y,j,B,act,res,pay⟩ := h
  have total := within_eval% stepBody at (env (i::js) ρ cap t u v) using [act]
  exact ⟨_,_,_,total,res,by omega⟩
end BitYScreen
#print axioms BitYScreen.end_step
