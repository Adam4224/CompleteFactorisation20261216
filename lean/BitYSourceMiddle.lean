module

public import BitYSourceAfter
public import BitYSourceReports

@[expose] public section

/-! The algebraic report is funded only by an algebraic quota entry.
Failed rational reports and short initial reads need no such call. -/
namespace BitYSource.Point
open BitXCode BitYCost BitYPublic
open BitYSetup.Field (OutcomeR)
open BitYProbeCount (frame input_eq)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report reject)
open FifthRecursiveSourceTransaction (Result)
open BitPrivatePointInput (rawTest acceptTest)
open BitYSource.Frame (Event expense retain)
open Floor.Rank (encode)
open BitYPre (indexed)
open BitYSparse (GoodReport)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
noncomputable section

variable {N p a b y Y base m i j k l n W M K A C : ℕ} {rat alg : Report}
  {ρ d e g x t : T} {on inner : Prop} {bits : List Bool} {v : ℕ×ℕ}
  {f : Kids.Branch N} {bad : ℤ} {localFrame : Bool}

variable {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
open BitPrivateReportInput (rational combined empty)
open BitPrivatePointInput (run afterRat afterAlg reportedFactor)
open BitYSparse (Yields)

open BitYFlagAccept (measured limit)
variable {s : Task N} {B : T} {fee : ReportFee}

theorem reject_rat (h : proper N rat) (eq : acceptTest s.y s.a rat.factors=false) :
    s.middle rh grh localFrame (some (rat,bits)) = declined N false bits := by
  simp only [Task.middle,afterRat,proper_clean h,eq,Bool.false_eq_true,ite_false]
  cases localFrame <;> rfl

theorem algebraic_spent (s : Task N) (localFrame : Bool) (rat : Report)
    {z : Option (Report × List Bool)} (arrived : ∀ alg t,z=some (alg,t) → proper N alg)
    (A C D : ℕ) :
    expense (A+D) C (s.post localFrame rat z)=expense A C (s.post localFrame rat z)+D := by
  rcases z with _|⟨alg,t⟩
  · rw [show s.post localFrame rat none=none from none_frame]
    simp only [expense]; omega
  have h := arrived _ _ rfl
  cases eq : acceptTest s.Y s.b alg.factors
  · rw [refuse h eq]
    change 1*(A+D)+0*C=1*A+0*C+D
    omega
  · rw [s.win localFrame rat h eq,accepted_cost,accepted_cost]
    omega

def middle (B : T) (l : Bool) :=
  let p := index 1
  let check := select BitYFlagAccept.code p.fst.snd.snd.fst p.snd.snd.fst (content .arg)
  T.branch .arg (.literal .nil) (.branch check (decline false (tail .arg))
    (.app (.lam (post l)) (callAlg B)))

def algCost (fee : ReportFee) (s : Task N) (M W : ℕ) :=
  phase N M W + (fee s.fast N s.base s.Y s.b + 82)

theorem middle_run (reader : ReportSpec B fee) (ok : Ready on s M W K)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reply : RRead RReport (s.first rh grh bits) x)
    (l : Bool) (w : T) :
    Receipt on (middle B l) (frame x (middle B l) (frame (data s bits) w ρ))
      (s.middle rh grh l (s.first rh grh bits))
      (limit (3*N.size+1)+60+expense (algCost fee s M W) (child N K)
        (s.middle rh grh l (s.first rh grh bits))) := by
  let env := frame x (middle B l) (frame (data s bits) w ρ)
  have a : Within .arg env x 2 := .arg
  rcases first : s.first rh grh bits with _|⟨rat,t⟩ <;> rw [first] at reply
  · change x=.nil at reply
    subst x
    rw [show s.middle rh grh l none=none from none_frame]
    exact ⟨_,_,a.no .literal,rfl,fun _=>by omega⟩
  obtain ⟨_,rfl,d,b',rfl,rep,ht⟩ := reply
  obtain rfl := input_eq ht
  have good := report_ok rh grh false N s.base s.y s.a rat bits t first
  have v := indexed 1 (ρ:=env) (x:=data s bits) rfl
  have test := measured good.1 rep.1 v.left.right.right.left
    v.right.right.left a.left.left.fst
  cases eq : acceptTest s.y s.a rat.factors <;> rw [eq] at test
  · rw [reject_rat good eq]
    obtain ⟨out,i,ev,hr,le⟩ := decline_run (on:=on) (N:=N) false (tail_run a)
    refine ⟨_,_,a.yes (test.no ev),hr,fun paid=>?_⟩
    have bd := le paid
    omega
  · rw [s.trial rh grh l good eq]
    have arrived : ∀ alg u,s.second rh grh t=some (alg,u) → proper N alg :=
      fun alg u hit=>s.second_ok rh grh alg t u hit
    obtain ⟨z,ev,rep'⟩ := alg_run (d:=d) (u:=middle B l) (w:=w) (ρ:=ρ) reader rh grh s bits t
    obtain ⟨out,j,go,r,bd⟩ := post_run (ρ:=ρ) ok rep rep' arrived l t (middle B l) w bits
    refine ⟨_,_,a.yes (test.yes (Within.app .lam ev go)),r,fun paid=>?_⟩
    unfold algCost
    rw [algebraic_spent _ _ _ arrived]
    have c := bd paid
    dsimp only at c
    omega

end
end BitYSource.Point
set_option linter.hashCommand false in
#print axioms BitYSource.Point.middle_run
