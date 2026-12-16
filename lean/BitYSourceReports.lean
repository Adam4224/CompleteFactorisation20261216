module

public import BitYSourcePost

@[expose] public section

/-! Instantiate the report reader only after the previous gate passes.
Above the active range the algebraic reader returns the empty report. -/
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

def ask (B high n base target a bits : T) :=
  T.app (.lam B) (.mk high (.mk n (.mk base (.mk target (.mk a bits)))))

def blank := T.pair .nil (.pair .nil .nil)

def callRat (B : T) :=
  let p := T.fst .arg
  ask B (.literal .nil) p.fst p.snd.snd.snd.snd.fst p.snd.snd.fst
    (.fst (.snd (.snd .arg))) (.snd (.snd (.snd (.snd .arg))))

def callAlg (B : T) :=
  let p := (index 1).fst
  let c := p.snd.snd.snd.snd
  let w := tail .arg
  T.branch c.snd.snd.snd.fst (accept (.literal blank) w)
    (ask B c.snd.snd.fst p.fst c.fst p.snd.snd.snd.fst (index 1).snd.snd.snd.fst w)

theorem rat_run (h : ReportSpec B fee) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (s : Task N) (bits : List Bool) {w : T} :
    ∃ z, Within (callRat B) (frame (data s bits) w ρ) z (fee false N s.base s.y s.a+45) ∧
      RRead RReport (s.first rh grh bits) z := by
  have a : Within .arg (frame (data s bits) w ρ) (data s bits) 2 := .arg
  obtain ⟨z,ev,ok⟩ := h rh grh false N s.base s.y s.a bits (.pair B (frame (data s bits) w ρ))
  have t := a.left.left.mk (a.left.right.right.right.right.left.mk
    (a.left.right.right.left.mk (a.right.right.left.mk a.right.right.right.right)))
  exact ⟨_,(Within.app .lam (.mk .literal t) ev).mono (by omega),ok⟩

theorem alg_run (h : ReportSpec B fee) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (s : Task N) (bits : List Bool) (t : List Bool) {u w : T} :
    ∃ z, Within (callAlg B) (frame (yes d (.bits t)) u (frame (data s bits) w ρ)) z
      (fee s.fast N s.base s.Y s.b+80) ∧ RRead RReport (s.second rh grh t) z := by
  let env := frame (yes d (.bits t)) u (frame (data s bits) w ρ)
  have a := indexed 1 (ρ:=env) (x:=data s bits) rfl
  have l := a.left.right.right.right.right
  have low := l.right.right.right.left
  have tape : Within (tail .arg) env (.bits t) 4 := tail_run Within.arg
  unfold Task.second
  cases eq : s.live <;> rw [eq] at low
  · exact ⟨_,(low.no (accept_run .literal tape)).mono (by omega),
      ⟨_,rfl,_,_,rfl,⟨rfl,rfl,trivial⟩,bool_bits t⟩⟩
  · obtain ⟨z,ev,ok⟩ := h rh grh s.fast N s.base s.Y s.b t (.pair B env)
    have data₀ := l.right.right.left.mk (a.left.left.mk (l.left.mk
      (a.left.right.right.right.left.mk (a.right.right.right.left.mk tape))))
    exact ⟨_,(low.yes (Within.app .lam data₀ ev)).mono (by omega),ok⟩

end
end BitYSource.Point
set_option linter.hashCommand false in
#print axioms BitYSource.Point.alg_run
