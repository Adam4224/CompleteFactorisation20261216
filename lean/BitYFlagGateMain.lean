module

public import BitYFlagGateRat
public import BitYPublicPoint

@[expose] public section

/-! Call the real paid closures captured in the mounted rank transaction.
The first and second launches share the field and differ only in target,
argument and suffix. -/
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

open BitYFlagPaid (full both childMax firstPay)
open BitYBackend (Rate Cost)
open BitAuxiliaryNumberSchedule (mount)
variable {k : ℕ} {X : ℕ→Type}

noncomputable def actual (p : Request) (v : ℕ×ℕ) (ρ : T) (a : Report) (r : T) : Stage :=
  let e := p.scope ρ v
  ⟨p,v,a,r,p.lazyReport p.y (p.rat v) e,p.lazyReport p.Y (p.alg v) e,p.lazyChild v e,e⟩

theorem initial_run (p : Request) (v : ℕ×ℕ) (ρ : T) (bits : List Bool) :
    let q := report p.rh p.grh p.fee p.N p.y (p.rat v) bits
    ∃ z, Call (p.lazyReport p.y (p.rat v) (p.scope ρ v)) (.bits bits) (.pair (num q.1) z)
      (full p.N p.fee p.y) ∧ RRead RReport q.2 z :=
  BitYFlagPaid.counted p.rh p.grh p.fee p.N p.y (p.rat v) (BitYFlagPaid.enough p.N p.y)
    bits (p.scope ρ v)

theorem later_run (p : Request) (v : ℕ×ℕ) (ρ : T) (a : Report) (r : T) (bits : List Bool) :
    (actual p v ρ a r).Closure (full p.N p.fee p.Y) bits :=
  BitYFlagPaid.counted p.rh p.grh p.fee p.N p.Y (p.alg v) (BitYFlagPaid.enough p.N p.Y)
    bits (p.scope ρ v)

def total (k N M L : ℕ) := both k N M L+7*M

theorem total_rate (late : 15≤k) {M L : Cost X} (m : Rate 0 M) (l : Rate 0 L) :
    Rate 0 (fun N x=>total k N (M N x) (L N x)) :=
  (BitYFlagPaid.both_rate late m l).add ((Rate.c 7).left m)

theorem total_first (p : Request) (base : p.y=(mount k p.N).base) (fee : p.fee=0) (M L : ℕ) :
    full p.N p.fee p.y≤total k p.N M L := by
  rw [fee,base]
  change firstPay k p.N≤_
  unfold total both
  omega

theorem total_later (p : Request) (fee : p.fee=0) (child : full p.N 0 p.Y≤childMax k p.N)
    (M L : ℕ) :
    Stage.bothFee p.N p.fee M (full p.N p.fee p.Y) L≤total k p.N M L := by
  rw [fee]
  simp only [Stage.bothFee,overhead,Nat.size_zero,total,both]
  omega

theorem total_no (p : Request) (fee : p.fee=0) (k M L : ℕ) :
    checks p.N+15*p.fee.size+1400≤total k p.N M L := by
  rw [fee]
  simp only [Nat.size_zero,total,both]
  omega

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.later_run
