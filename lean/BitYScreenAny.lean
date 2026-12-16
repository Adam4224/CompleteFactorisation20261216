module

public import BitYScreenTally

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
open BitPrivateBandTest (member)
def anyT : List (Fin 5) → T
  | [] => T.nil.literal
  | i::js => .branch (testT .outer (num i.val).literal T.arg.fst.fst) (anyT js) (.literal (.bit true))

def anyCost (w : ℕ) := 5*(testFee w+14)+2

theorem some_run {fs : Factors} {z : ℕ × ℕ} (hn : N.size≤w) (hz : z.1.size≤w) (js : List (Fin 5)) :
    Within (anyT js) (.pair (factorsTree (z::fs)) (.pair t (num N)))
      (.bit (js.any (fun j => member N j z.1))) (js.length*(testFee w+14)+2) := by
  induction js with
  | nil => rw [List.length_nil,zero_mul]; exact Within.literal.mono (by decide)
  | cons i js ih =>
    let e := T.pair (factorsTree (z::fs)) (.pair t (num N))
    have arg : Within T.arg e (factorsTree (z::fs)) 2 := .arg
    have q := test_run (i:=i) (show Within T.outer e (num N) 3 from .outer) .literal arg.left.left hn hz
    rw [anyT,List.length_cons,Nat.succ_mul,List.any_cons]
    cases h : member N i z.1 with
    | false =>
      rw [h] at q
      exact (q.no ih).mono (by omega)
    | true =>
      rw [h] at q
      exact (q.yes .literal).mono (by omega)

def allT := T.branch .arg (.literal (.bit true))
  (.branch (anyT (List.finRange 5)) (.literal .nil) (T.self.app T.arg.snd))

def validPe (N : ℕ) (z : ℕ × ℕ) := decide (∃ i : Fin 5, member N i z.1=true)

theorem exists_eq (N : ℕ) (z : ℕ × ℕ) :
    (List.finRange 5).any (fun i=>member N i z.1)=validPe N z := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,validPe]

theorem all_run {fs : Factors} (hn : N.size≤w) (narrow : Narrow w fs) :
    Within allT (.pair (factorsTree fs) (.pair allT (num N)))
      (.bit (fs.all (validPe N))) (fs.length*(anyCost w+20)+10) := by
  induction fs with
  | nil => rw [List.length_nil,zero_mul]; exact (Within.arg.no .literal).mono (by decide)
  | cons z zs ih =>
    let e := T.pair (factorsTree (z::zs)) (.pair allT (num N))
    have arg : Within T.arg e (factorsTree (z::zs)) 2 := .arg
    have q := some_run (t:=allT) (fs:=zs) (z:=z) hn (narrow z (List.mem_cons_self ..)) (List.finRange 5)
    rw [exists_eq,List.length_finRange] at q
    have ch := ih (fun x hx => narrow x (List.mem_cons_of_mem _ hx))
    rw [List.all_cons,List.length_cons,Nat.succ_mul]
    cases h : validPe N z with
    | false =>
      rw [h] at q
      exact (arg.yes (q.no .literal)).mono (by unfold anyCost; omega)
    | true =>
      rw [h] at q
      exact (arg.yes (q.yes (.app .self arg.right ch))).mono (by unfold anyCost; omega)
end BitYScreen
#print axioms BitYScreen.all_run
