module

public import BitYSourceDriver
public import BitYSourceSchedule

@[expose] public section

/-! Private top and internal frames use the same three quota registers.
Only internal frames restore the incoming prime to a returned row. -/
namespace BitYSource.Rank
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

structure Region (N : ℕ) where
  Q : ℕ
  r : ℕ
  n : ℕ
  F : FieldIncidences.Form (n+2)
  f : T
  W : ℕ
  K : ℕ
  coeff : ∀ j, Call f (num j.val) (integer (F j)) K
  lim : ∀ j, (F j).natAbs.size ≤ W
  bad : ℤ

namespace Region
variable (a : Region N) (p s : ℕ) (child : Kids.Branch N) (g : T)
def header :=
  T.pair (num N) (.pair (num a.Q) (.pair (num a.r) (.pair (num (a.n+2))
    (.pair a.f (integer a.bad)))))

def internal (b : BitPrivateInternalInput.Params) : Request N :=
  ⟨⟨p,b.fieldSize,b.width,a.Q,a.r,s⟩,a.n+2,a.F,a.f,a.W,a.K,a.coeff,a.lim,
    ⟨p,b.rational,2^b.cut,2^b.lower,b.room,b.high,decide (b.cut≤b.upper),a.bad,child,g⟩⟩

def top (b : BitPrivateTopInput.Params) : Request N :=
  ⟨⟨p,b.fieldSize,b.width,a.Q,a.r,s⟩,a.n+2,a.F,a.f,a.W,a.K,a.coeff,a.lim,
    ⟨p,b.rational,b.target,b.base,N.size+1,true,true,a.bad,child,g⟩⟩

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
open Point (applyFrame Task)
theorem map_true {n : ℕ}
    (z : Input (FifthRecursiveSourceTransaction.Result n Unit)) (bits : List Bool) :
    applyFrame true (z bits) = transform z ReachedInternalLiveDraft.internalize bits := by
  unfold transform thenRead
  cases z bits <;> rfl

theorem int_trial (b : BitPrivateInternalInput.Params) :
    (a.internal p s child g b).trial rh grh true =
    BitPrivateInternalInput.trial rh grh execute N p a.Q a.r s b a.F a.bad child := by
  unfold Request.trial BitPrivateInternalInput.trial
  congr 1
  funext k
  simp only [Request.after,internal,BitPrivateInternalInput.afterRank]
  cases PhysicalStripRank.decode p b.fieldSize b.width a.Q a.r s k
  · rfl
  · funext bits
    simp only [Request.task,Task.play,Task.first,Task.second,Task.children,ite_true,
      map_true, BitPrivateReportInput.internal, decide_eq_true_eq, BitYSource.read, Bool.false_eq_true,
      ite_false]

theorem top_trial (b : BitPrivateTopInput.Params) (m : ZMod p) :
    (a.top p m.val child g b).trial rh grh false =
    BitPrivateTopInput.trial rh grh execute N p a.Q a.r m b a.F a.bad child := by
  rfl

end Region
end
end BitYSource.Rank
set_option linter.hashCommand false in
#print axioms BitYSource.Rank.Region.int_trial
