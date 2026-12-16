module

public import BitYReconstructArchivePaid
public import BitYBackendRational

@[expose] public section

/-! A common subexponential width bound on the actual backend input.
The reached volume condition is needed only for local row scans. -/
noncomputable section
namespace BitYReconstruct
open Filter
open BitYBackend (Call Rate ratWidth rat_small)
open BitYReconstructArchive (width)
open NativeMixedLedger (FieldSlot)
open BitPublicBackendClock (keyWidths)
open BitPublicRationalReserve (exponentMass)
open BitPublicBackendReserve (publicBudget)
open BitYSparse (volume)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {k N : ℕ}

def inputWidth (x : Call k N) :=
  width x.archive + (exponentMass x.signed).size + keyWidths x.signed + ratWidth k N +
    (publicBudget 0 x.archive x.F x.ids).size + (x.n+x.m+3)

theorem inputLimits (x : Call k N) :
    width x.archive ≤ inputWidth x ∧ (exponentMass x.signed).size ≤ inputWidth x ∧
    keyWidths x.signed ≤ inputWidth x ∧ ratWidth k N ≤ inputWidth x ∧
    (publicBudget 0 x.archive x.F x.ids).size ≤ inputWidth x ∧ x.n+x.m+3 ≤ inputWidth x := by
  unfold inputWidth
  omega

theorem level_le (x : Call k N) (j : FieldSlot N.size) : x.F.level j+3 ≤ inputWidth x := by
  apply le_trans _ (inputLimits x).2.2.2.2.2
  cases j with
  | none => change x.n+3 ≤ _; omega
  | some _ => change x.m+3 ≤ _; omega

theorem volume_le (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Call k N, ∀ i, volume (x.archive.record i) ≤ inputWidth x := by
  filter_upwards [Call.reached late] with N h
  intro x i
  have lim := (inputLimits x).2.2.2.1
  unfold ratWidth at lim
  exact ((h x).2 i).1.trans (by omega)

theorem inputWidth_rate (late : 15≤k) : Rate (X:=Call k) 0 (fun _ x=>inputWidth x) := by
  have left := BitYBackend.binary (by norm_num : (0:ℝ)<83/100)
  have right := BitYBackend.binary (LateAuxiliaryExecutionArithmetic.auxDegree (by omega : 12≤k)).1
  have degree : Rate (X:=Call k) 0 (fun _ x=>x.n+x.m+3) := by
    refine (Rate.small (left.add right)).mono (Eventually.of_forall ?_)
    intro N x
    have m : x.n+2 ≤ 2^(x.n+2) := Nat.lt_two_pow_self.le
    have u : x.m+2 ≤ 2^(x.m+2) := Nat.lt_two_pow_self.le
    change x.n+x.m+3 ≤ 2^FifthWindowCase.mainDegree N + 2^LateAuxiliarySchedule.fieldDegree k N
    rw [←x.dn,←x.dm]
    omega
  have row : Rate (X:=Call k) 0 (fun _ x=>width x.archive) :=
    Rate.bits.size.add (Call.rows_rate late).size
  exact ((((row.add (Call.exp_rate late)).add (Call.key_rate late)).add
    (Rate.small (rat_small k))).add (Call.public_price late).size).add degree

end BitYReconstruct
#print axioms BitYReconstruct.inputWidth_rate
#print axioms BitYReconstruct.volume_le
