module

public import BitYFlagGateAlg

@[expose] public section

/-! Composition of the two gates on the exact input suffix. No oracle
for algebraic verification is charged when the read ends early. -/
noncomputable section
namespace BitYFlagGates
open BitXCode BitYCost BitYPublic
open BitXCode (index)
open BitYSparseCode (push idx)
open BitYPublic.Transaction (Bound Request bonus_run recover)
open BitYPrivate (RFactors)
open BitYFlagPaid (checks)
open BitPrivatePointInput (acceptTest)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedGateWiring (Report)
open BitAuxiliaryPaidDrive (Pay billedCandidate)
set_option maxRecDepth 34000
set_option maxHeartbeats 3900000
set_option autoImplicit false
variable {fee N prime y Y a b i j n L H M : ℕ} {x r s f g ρ z : T} {bits tail : List Bool}
variable {ans : ℕ × Option (Result N Unit × List Bool)}

open BitYFlagPaid (RReport)
open BitPrivatePointInput (reportedFactor)
open BitAuxiliaryPaidPoint (afterRat afterAlg)
open BitAuxiliaryPaidReport (report descend)
open BitAuxiliaryPaidDrive (bind)
open Floor.Rank (encode)
open BitYSparse (GoodReport)

namespace Stage
variable (d : Stage)

def Closure (i : ℕ) (bits : List Bool) :=
  ∃ t, Call d.g (.bits bits) (.pair (num (d.reportPay bits).1) t) i ∧
    RRead RReport (d.reportPay bits).2 t

def Passes (bits : List Bool) (M L H : ℕ) :=
  ∀ s w, (d.reportPay bits).2=some (s,w) → ∀ t, RReport s t →
    s.gcdInput=none ∧ Lookup d.p.N t ∧
    (acceptTest d.p.Y (d.p.alg d.v) s.factors=true →
      (d.result s w).1.size≤M → d.CommitAt s t w L H)

def bothFee (N fee M i L : ℕ) := i+L+2*overhead N fee M+79*M+1040

theorem rational_paid
    (clean : d.first.gcdInput=none) (look : Lookup d.p.N d.r)
    (rep : RReport d.first d.r) (good : GoodReport (3*d.p.N.size+1) d.first)
    (check : acceptTest d.p.y (d.p.rat d.v) d.first.factors=true)
    (width : (d.remaining bits).1.size≤M)
    (receipt : d.Closure i bits) (commits : d.Passes bits M L H) :
    Bound rCall d.start bits (d.remaining bits)
      (bothFee d.p.N d.p.fee M i L + d.charge H (d.remaining bits)) := by
  have equivalent : d.remaining bits =
      (d.p.fee+(d.pass bits).1,(d.pass bits).2) := by
    have clear : reportedFactor d.p.N d.first=none := by unfold reportedFactor; rw [clean]
    unfold remaining afterRat
    rw [clear]
    simp only [check,ite_true]
    rfl
  rw [equivalent] at width ⊢
  have small := (Nat.size_le_size (Nat.le_add_left (d.pass bits).1 d.p.fee)).trans width
  let j := L+overhead d.p.N d.p.fee M+250+d.charge H (d.pass bits)
  have calls (s : Report) (w : List Bool) (hit : (d.reportPay bits).2=some (s,w))
      (t : T) (r : RReport s t) :
      Bound aCall (push t aCall d.gate) w (d.final s w) j := by
    have split : d.pass bits=((d.reportPay bits).1+(d.final s w).1,(d.final s w).2) := by
      unfold pass BitAuxiliaryPaidDrive.bind
      dsimp only
      rw [hit]
    have fit := small
    rw [split] at fit
    have room := (Nat.size_le_size (Nat.le_add_left (d.final s w).1 (d.reportPay bits).1)).trans fit
    obtain ⟨eq,u,ok⟩ := commits s w hit t r
    have bound := BitYSparse.auxiliary_ok d.p.rh d.p.grh d.p.fee d.p.N d.p.Y (d.p.alg d.v)
      (3*d.p.N.size+1) (Nat.lt_succ_self _) s bits w hit
    unfold j
    rw [split]
    exact d.algebraic_paid s t eq u r bound room ok
  have env : Within (index 2) d.gate d.g 6 := idx 2 _ rfl
  have bound := bind_paid (initial:=d.reportPay) (after:=d.final) env receipt calls
  unfold gate inside ratOpen at bound
  have r := call_rat (pass_rat look (decision good rep.1 check) small bound)
  refine r.mono ?_
  change i+j+79*(d.pass bits).1.size+540+overhead d.p.N d.p.fee M+250≤_
  unfold j bothFee charge
  dsimp only
  omega

end Stage

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.Stage.rational_paid
