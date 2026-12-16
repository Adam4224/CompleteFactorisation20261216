module

public import BitYSourceClimbStage

@[expose] public section

/-! The actual depth cap applies to lookup indices and to redispatch.
No term is charged for unvisited suffix lengths. -/
namespace BitYSource.Climb
open BitXCode BitYCost BitYPublic
open BitYProbeCount (frame input_eq fstFast sndFast)
open BitYFeasible (Small Fast Num)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateBudgetedRank (Strip)
open BitYBackend (Rate Cost)
open Floor.Strip (tree size)
open BitCantorBudgetedTrial (execute)
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000
noncomputable section

variable {N i j k l U V W M K L D : ℕ} {P Q B ρ x y z t : T} {bits : List Bool}
  {on : Prop} {fee : ReportFee}

open BitPrivateRecursiveInput (Schedule Level legalTest)
open Rank.Region (power power_run power_bound Width)
open BitYPre (le_apply succ_apply)
open BitYArithmetic (powStepCost powCost)
open Rank (Region)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
variable {S : Schedule} {h p m : ℕ} {g v loopCode : T} {f : Kids.Branch N}
  {a : Region N} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

open Rank.Region (capacity scale overhead innerCount invoke inner_call)
open BitPrivateRecursiveInput (run launch)
open BitYSource.Frame (pred_run ResultBound)

theorem count (reader : ReportSpec B fee)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (r : RSchedule S v) (cost : on → Point.Model fee D)
    (good : on → Support rh grh a S v M W)
    (ok : h+j≤N.size.size+5) :
    Again on (recursor rh grh a S h j) (closure B a v) h j (amount D N M W S h j) := by
  induction h generalizing j with
  | zero =>
    intro p _ _ t bits
    let e := T.pair (pair 0 j (Kids.arg p t bits)) (closure B a v)
    have u : Within .arg e (pair 0 j (Kids.arg p t bits)) 2 := .arg
    have no := u.left
    rw [num_zero] at no
    refine ⟨_,_,Call.body (no.no (accept_run .literal u.right.right.right.right)),?_,
      fun _=>by rw [amount]; omega⟩
    unfold recursor
    rw [run]
    exact ⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩
  | succ h ih =>
    intro p prime small t bits
    let e := T.pair (pair (h+1) j (Kids.arg p t bits)) (closure B a v)
    have u : Within .arg e (pair (h+1) j (Kids.arg p t bits)) 2 := .arg
    have c : Within .outer e (.pair a.header v) 3 := .outer
    obtain ⟨y,i,ev,rep,le⟩ := lookup (j:=j+1) r good (by omega)
    obtain ⟨out,k,go,ok',bd⟩ := stage_call reader rh grh r cost good ok rep
      (ih (j:=j+1) (by omega)) prime small t bits
    have fetch := ev.run c.right.snd.snd.fst (succ_apply u.right.left)
    refine ⟨_,_,Call.body (u.left.positive (by omega) (Within.app .lam fetch go)),
      ok',fun paid=>?_⟩
    have i₁ := le paid
    have i₂ := bd paid
    have i₃ := BitYPre.size_self j
    have i₄ := BitYPre.size_self N.size
    rw [amount]
    omega

def start (B : T) (a : Region N) (v : T) (h j : ℕ) :=
  T.pair (gate true) (pair h j (closure B a v))

theorem launch_ready (reader : ReportSpec B fee)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (r : RSchedule S v) (cost : on → Point.Model fee D)
    (good : on → Support rh grh a S v M W)
    (ok : h+j≤N.size.size+5) :
    Kids.Ready on (launch rh grh execute N a.Q a.r S a.F a.bad h j)
      (start B a v h j) W (toll N M + amount D N M W S h j) := by
  intro p prime small t bits
  have main := rec_guard rh grh true r (fun paid=>(good paid).span) a
    (count reader rh grh r cost good ok) (fun paid=>(good paid).thin _ _ ok) p prime small t bits
  by_cases e : p≤2^S.terminal
  · simpa only [launch,recursor,start,closure,e,decide_true,Bool.and_self,ite_true] using main
  by_cases leg : legalTest S.terminal S.maxLabel p
  · simpa only [launch,recursor,start,closure,ite_eq_left leg,ite_eq_right e,decide_eq_false e,Bool.and_false,
      Bool.false_eq_true,ite_false] using main
  simpa only [launch,recursor,start,closure,ite_eq_right leg,ite_eq_right e,decide_eq_false e,Bool.and_false,
    Bool.false_eq_true,ite_false] using main

end
end BitYSource.Climb
set_option linter.hashCommand false in
#print axioms BitYSource.Climb.launch_ready
