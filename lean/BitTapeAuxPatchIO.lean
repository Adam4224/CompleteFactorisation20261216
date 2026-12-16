module

public import BitTapeAuxPatch
public import BitTapeTrialGates
public import BitTapeChoice

@[expose] public section

/-! The mode is part of the serialized continuation. Restore the prime
on the exact side divided by it, before making child requests. -/
noncomputable section
namespace BitTape.Trial.Auxiliary
open BitXCode (T num integer)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Point (Params Task)
open BitYSource
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report)
open TreeIO (state width)
open LateInternalGatePrices (genus)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 70000
variable {N M d : ℕ} {r : Request N} {l : Bool} {ctx : T}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool}

open BitPrivatePointInput (acceptTest rawTest)
open BitPrivateChildrenInput (childList)
open BitTape.Private.Log (atomTree)
open Point (proper parent)
open BitYFlagAccept (measured limit)
open BitYSparse (FactorRoom)
open BitYPrivate (listTree)
open BitYPublic.Floor.Rank (encode)
variable {s : Task N} {rat alg : Report}

open Point (reportFactor native_bound scale_pos)
open ScreenReport (All)
open BitYSource.Frame (expense)
variable {P : Draw.Block Pair.Port}

open BitYPublic.Floor.Rank (decoded rep chosen)
open BitYPublic.Transaction (raw rawCharge)
open BitYSource.Rank (Job)
open BitYSource.Rank.Request (maxJob)
variable {i : ℕ} {entry : T}

open BitYPublic.Transaction (along)
open BitYProbeCount (fstFast)
open AuxiliaryExecutedFrame (Mode)
open BitPrivateBudgetedRank (Strip)
open LateAuxiliaryFloorRank (residue)
open BitPrivateRankInput (rankThen)
open FifthRecursiveSourceTransaction (Result)
open BitAuxiliaryTrialCursor (trialNumbers)

open Pair (Port)
open Private.Log (factorsTree pointTree)
variable {m : Mode}

noncomputable def context (m : Mode) (ctx : T) :=
  T.pair (.pair (.bit (inside m)) (num m.prime)) ctx

noncomputable def route := code (.mk .arg (.fst (.fst (.fst .arg))))
noncomputable def ask := code (.mk .arg (.literal (.bit true)))
noncomputable def close (l : Bool) : T :=
  let v := T.fst .arg
  let x := v.snd.fst
  let p := T.snd (.fst (.fst (.snd .arg)))
  let y := T.mk p (.literal (num 1))
  let rat := x.snd.snd.fst
  let alg := x.snd.snd.snd.fst
  let atom := T.mk x.fst (.mk x.snd.fst (.mk (if l then rat else .mk y rat)
    (.mk (if l then .mk y alg else alg) (.literal .nil))))
  code (.mk (.branch v.fst v (.mk (.literal (.bit true)) (.mk atom v.snd.snd))) (.literal (.bit false)))

theorem route_run (m : Mode) (ctx : T) (r : Request N) :
    Call route (request (context m ctx) r)
      (.pair (request (context m ctx) r) (.bit (inside m))) 20 := by
  apply Call.body
  have a : Within .arg (TreeIO.frame route.left (request (context m ctx) r) .nil)
      (request (context m ctx) r) 2 := Within.arg
  exact (a.mk a.left.left.left).mono (by omega)

theorem ask_run (q : T) : Call ask q (.pair q (.bit true)) 20 := by
  apply Call.body
  exact (Within.mk Within.arg Within.literal).mono (by omega)

theorem close_run (m : Mode) (ctx : T) (r : Request N) (v : Plan) :
    Call (close (inside m)) (.pair (tree v) (request (context m ctx) r))
      (.pair (tree (fixup m v)) (.bit false)) 200 := by
  unfold close code
  apply Call.body
  have a (ρ x : T) : Within .arg (TreeIO.frame ρ x .nil) x 2 := Within.arg
  have arg := a (close (inside m)).left (.pair (tree v) (request (context m ctx) r))
  cases v with
  | early b => exact ((arg.left.left.no arg.left).mk Within.literal).mono (by omega)
  | run x qs =>
    have atom := arg.left.right.left
    have elem : Within (.mk (.snd (.fst (.fst (.snd .arg)))) (.literal (num 1)))
        (TreeIO.frame (close (inside m)).left (.pair (tree (.run x qs)) (request (context m ctx) r)) .nil)
        (pointTree (m.prime,1)) 20 :=
      (arg.right.left.left.right.mk Within.literal).mono (by omega)
    cases m
    · exact ((arg.left.left.yes (Within.mk Within.literal
        ((atom.left.mk (atom.right.left.mk ((elem.mk atom.right.right.left).mk
          (atom.right.right.right.left.mk Within.literal)))).mk arg.left.right.right))).mk Within.literal).mono (by omega)
    · exact ((arg.left.left.yes (Within.mk Within.literal
        ((atom.left.mk (atom.right.left.mk (atom.right.right.left.mk
          ((elem.mk atom.right.right.right.left).mk Within.literal)))).mk arg.left.right.right))).mk Within.literal).mono (by omega)

theorem increase (m : Mode) (v : Plan) :
    width (tree (fixup m v)) ≤ width (tree v)+width (num m.prime)+20 := by
  cases v with
  | early b => exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  | run x qs =>
    have one : width (num 1)≤12 := by decide
    cases m <;>
      simp only [fixup,insert,tree,atomTree,factorsTree,pointTree,BitYPrivate.pairTree,
        listTree,List.foldr_cons,TreeIO.pair_width,AuxiliaryExecutedFrame.Mode.prime] <;> omega

noncomputable def reset (_ : View Port Cell) : Port → Cmd Cell
  | .second => .push (.bit true)
  | _ => .stay

noncomputable def select (Q : Bool → Draw.Block Port) :=
  (TreeIO.body route).draw.seq (Draw.Block.choose (fun v=>(v .second).isSome)
    (Q true) ((Order.Control.one reset).draw.seq (Q false)))

theorem select_exec {Q : Bool → Draw.Block Port} {x : T} {n : ℕ}
    (h : (Q (inside m)).Exec (state (request (context m ctx) r) true) (state x false) bits n)
    (fit : width (request (context m ctx) r)≤M) :
    (select Q).Exec (state (request (context m ctx) r) true) (state x false) bits
      (TreeIO.fee route (2*M+20)+n+5) := by
  let u := request (context m ctx) r
  have rd := ((TreeIO.one (route_run m ctx r)).mono
    ((Nat.le_add_right _ 2).trans ((TreeIO.each route).choose_spec _ _ _ _ |>.trans
      (Nat.pow_le_pow_left (show width u+width u+20+2≤2*M+20+2 by dsimp [u];omega) _)
      |>.trans (le_refl (TreeIO.fee route (2*M+20))) |>.trans (le_refl _))))
  have sel : (Draw.Block.choose (fun v=>(v Port.second).isSome) (Q true)
      ((Order.Control.one reset).draw.seq (Q false))).Exec (state u (inside m)) (state x false) bits (n+4) := by
    change (Q (inside m)).Exec (state u true) _ _ _ at h
    cases e : inside m <;> rw [e] at h
    · have a : (Order.Control.one reset).Exec (state u false) (state u true) 1 :=
        Order.Control.exec _ _ _ (by intro i;cases i <;> rfl)
      exact (Draw.Block.choose_no (cond:=fun v=>(v Port.second).isSome) rfl (a.draw.seq h)).mono (by omega)
    · exact (Draw.Block.choose_yes (cond:=fun v=>(v Port.second).isSome) rfl h).mono (by omega)
  exact (rd.draw.seq sel).mono (by omega)

end BitTape.Trial.Auxiliary
#print axioms BitTape.Trial.Auxiliary.select_exec
#print axioms BitTape.Trial.Auxiliary.close_run
