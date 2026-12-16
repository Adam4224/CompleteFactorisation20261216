module

public import BitYFlagGateMain
public import BitYFlagReportDecline

@[expose] public section

/-! Both paid report walks run at the selected frame. Only an accepted
pair of reports can enter the child descent and commit calculation. -/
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


open BitYFlagLaunch (Parts no_gcd reported_counted decline)
open BitAuxiliaryNumberSchedule (mount)
variable {k : ℕ}

def Needs (p : Request) (v : ℕ×ℕ) (ρ : T) (bits : List Bool) (M L H : ℕ) :=
  ∀ a w, (p.initial v bits).2=some (a,w) → GoodReport (3*p.N.size+1) a →
  ∀ t, RReport a t → acceptTest p.y (p.rat v) a.factors=true →
    let d := actual p v ρ a t
    ∀ s tail, (d.reportPay w).2=some (s,tail) → ∀ u, RReport s u →
      GoodReport (3*p.N.size+1) s → acceptTest p.Y (p.alg v) s.factors=true →
      (d.result s tail).1.size≤M → d.CommitAt s u tail L H

theorem lookup {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {a : Report}
    (hit : (report rh grh fee N y n bits).2=some (a,tail)) (rep : RReport a r) :
    Lookup N r := fun ha hb => (reported_counted hit rep ha hb).2

theorem parts (p : Request) (v : ℕ×ℕ) (ρ : T) (bits : List Bool)
    (fee : p.fee=0) (base : p.y=(mount k p.N).base)
    (child : BitYFlagPaid.full p.N 0 p.Y ≤ BitYFlagPaid.childMax k p.N)
    (more : Needs p v ρ bits M L H) :
    Parts p v ρ bits M (total k p.N M L) H := by
  constructor
  · intro _
    obtain ⟨z,c,r⟩ := initial_run p v ρ bits
    exact ⟨z,c.mono (total_first p base fee M L),r⟩
  intro a w hit good width t rep
  cases ok : acceptTest p.y (p.rat v) a.factors with
  | false =>
    have dec : Decision p.N p.y (p.rat v) t false := decision (N:=p.N) (r:=t) good rep.1 ok
    unfold Decision at dec
    have c := decline p v ρ bits w a hit rep ok (L:=checks p.N) dec
    exact c.mono ((total_no p fee k M L).trans (Nat.le_add_right _ _))
  | true =>
    let d := actual p v ρ a t
    have h : d.Passes w M L H := by
      intro s tail got u r
      change (report p.rh p.grh p.fee p.N p.Y (p.alg v) w).2=some (s,tail) at got
      have room := BitYSparse.auxiliary_ok p.rh p.grh p.fee p.N p.Y (p.alg v)
        (3*p.N.size+1) (Nat.lt_succ_self _) s w tail got
      exact ⟨no_gcd got, lookup got r,more a w hit good t rep ok s tail got u r room⟩
    have paid := d.rational_paid (no_gcd hit) (lookup hit rep) rep good ok width
      (later_run p v ρ a t w) h
    exact paid.mono (Nat.add_le_add_right (total_later p fee child M L) _)

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.parts
