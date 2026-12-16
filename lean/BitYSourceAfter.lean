module

public import BitYSourcePost

@[expose] public section

/-! Acceptance test and debit conservation at the algebraic gate. -/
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

theorem post_run (ok : Ready on s M W K) (r : RReport rat d)
    {z : Option (Report × List Bool)} (reply : RRead RReport z x)
    (arrived : ∀ alg t,z=some (alg,t) → proper N alg)
    (localFrame : Bool) (rest : List Bool) (u w : T) (v₀ : List Bool) :
    Receipt on (post localFrame)
      (frame x (post localFrame) (frame (yes d (.bits rest)) u (frame (data s v₀) w ρ)))
      (s.post localFrame rat z)
      (expense (phase N M W) (child N K) (s.post localFrame rat z)) := by
  let env := frame x (post localFrame) (frame (yes d (.bits rest)) u (frame (data s v₀) w ρ))
  have a : Within .arg env x 2 := .arg
  rcases z with _|⟨alg,t⟩
  · change x=.nil at reply
    subst x
    rw [show s.post localFrame rat none=none from none_frame]
    exact ⟨_,_,a.no .literal,rfl,fun _=>by simp only [expense,phase]; omega⟩
  obtain ⟨_,rfl,e,b',rfl,rep,ht⟩ := reply
  obtain rfl := input_eq ht
  have good := arrived alg t rfl
  have v := indexed 2 (ρ:=env) (x:=data s v₀) rfl
  have test := measured good.1 rep.1 v.left.right.right.right.left
    v.right.right.right.left a.left.left.fst
  cases eq : acceptTest s.Y s.b alg.factors <;> rw [eq] at test
  · rw [refuse good eq]
    obtain ⟨out,i,ev,hr,le⟩ := decline_run (on:=on) (N:=N) true (tail_run a)
    refine ⟨_,_,a.yes (test.no ev),hr,fun paid=>?_⟩
    have bd := le paid
    change _ ≤ 1*phase N M W + 0*child N K
    unfold phase
    omega
  · rw [s.win localFrame rat good eq,accepted_cost]
    obtain ⟨out,i,ev,hr,le⟩ := finish (ρ:=ρ) (bits:=t) ok good r rep localFrame rest u w v₀
    refine ⟨_,_,a.yes (test.yes ev),hr,fun paid=>?_⟩
    have bd := le paid
    unfold phase
    omega

end
end BitYSource.Point
set_option linter.hashCommand false in
#print axioms BitYSource.Point.post_run
