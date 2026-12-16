module

public import BitYScreenCount
public import BitYScreenMember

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
open BitYPre (succ_apply)
open BitPrivateBandTest (member)

def tallyBody : T :=
  let recCall := T.self.app T.arg.snd
  let first := T.arg.fst.fst
  let used := (T.mk (.literal appears) first).app T.arg.snd
  let good := testT T.outer.fst T.outer.snd first
  .branch .arg (.literal (num 0)) (.branch used
    (.branch good recCall (succCode.app recCall)) recCall)

def tallyStep (w : ℕ) := w*(76*w+150)+testFee w+15*w+200

theorem tally_run {fs : Factors} (hn : N.size≤w) (len : fs.length≤w) (narrow : Narrow w fs) (i : Fin 5) :
    Within tallyBody (.pair (factorsTree fs) (.pair tallyBody (.pair (num N) (num i.val))))
      (num (tally N i fs)) (fs.length*tallyStep w+10) := by
  induction fs with
  | nil =>
    rw [List.length_nil,zero_mul,show tally N i []=0 by simp [tally]]
    exact (Within.arg.no .literal).mono (by decide)
  | cons z zs ih =>
    rw [List.length_cons] at len
    let e := T.pair (factorsTree (z::zs)) (.pair tallyBody (.pair (num N) (num i.val)))
    have h : Within T.arg e (factorsTree (z::zs)) 2 := .arg
    have ns : Within T.outer e (.pair (num N) (num i.val)) 3 := .outer
    have hp := narrow z (List.mem_cons_self ..)
    have child := ih (by omega) (fun r hr=>narrow r (List.mem_cons_of_mem _ hr))
    have recCall := Within.app (Within.self (x:=factorsTree (z::zs))) h.right child
    have used := Within.app (.mk .literal h.left.left) h.right (appears_run zs hp)
    have ok := test_run (i:=i) ns.left ns.right h.left.left hn hp
    have cost := Nat.mul_le_mul_right (76*w+150) (show zs.length≤w by omega)
    have bound := (BitYPre.size_self (tally N i zs)).trans (tally_le N i zs)
    rw [List.length_cons,Nat.succ_mul,tally_step]
    by_cases hit : z.1∈zs.map Prod.fst
    · rw [ite_eq_left hit]
      rw [decide_eq_true hit] at used
      exact (h.yes (used.yes recCall)).mono (by unfold tallyStep; omega)
    rw [ite_eq_right hit]
    rw [decide_eq_false hit] at used
    cases valid : member N i z.1 with
    | false =>
      rw [valid] at ok
      exact (h.yes (used.no (ok.no recCall))).mono (by unfold tallyStep; omega)
    | true =>
      rw [valid] at ok
      exact (h.yes (used.no (ok.yes (succ_apply recCall)))).mono (by unfold tallyStep; omega)

end BitYScreen
#print axioms BitYScreen.tally_run
