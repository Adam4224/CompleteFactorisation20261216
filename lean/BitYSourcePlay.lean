module

public import BitYSourceMiddle

@[expose] public section

/-! Charge the raw, algebraic and candidate gates independently. -/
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

open Transaction (rawCharge)

def body (B : T) (l : Bool) :=
  T.branch (.app YPrograms.code.BitPrivatePointInput.rawTest (.fst (.snd .arg)))
    (decline false (.snd (.snd (.snd (.snd .arg)))))
    (.app (.lam (middle B l)) (callRat B))

def rawCost (fee : ReportFee) (s : Task N) :=
  rawCharge s.v + fee false N s.base s.y s.a + limit (3*N.size+1) + 120

theorem play_run (reader : ReportSpec B fee) (ok : Ready on s M W K)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (bits : List Bool) (l : Bool) (ρ : T) :
    Receipt on (body B l) (frame (data s bits) (body B l) ρ) (s.play rh grh l bits)
      (rawCost fee s+expense (algCost fee s M W) (child N K) (s.play rh grh l bits)) := by
  have a : Within .arg (frame (data s bits) (body B l) ρ) (data s bits) 2 := .arg
  have guard := Transaction.raw a.right.left
  cases h : rawTest s.v <;> rw [h] at guard
  · have eq : s.play rh grh l bits=declined N false bits := by
      simp only [Task.play,run,h,Bool.false_eq_true,ite_false]
      cases l <;> rfl
    rw [eq]
    obtain ⟨out,i,ev,rep,bd⟩ := decline_run (N:=N) (on:=on) false a.right.right.right.right
    refine ⟨_,_,guard.no ev,rep,fun paid=>?_⟩
    have le := bd paid
    unfold rawCost
    omega
  · rw [s.start rh grh l h]
    obtain ⟨out,ev,rep⟩ := rat_run (ρ:=ρ) (w:=body B l) reader rh grh s bits
    obtain ⟨z,j,go,ok',bd⟩ := middle_run (ρ:=ρ) reader ok rh grh rep l (body B l)
    refine ⟨_,_,guard.yes (Within.app .lam ev go),ok',fun paid=>?_⟩
    have le := bd paid
    unfold rawCost
    omega

theorem mono {D : ℕ} {u : Event N} (h : A≤D) : expense A C u ≤ expense D C u := by
  rcases u with _|⟨z,t⟩
  · exact Nat.add_le_add_right h _
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

end
end BitYSource.Point
set_option linter.hashCommand false in
#print axioms BitYSource.Point.play_run
