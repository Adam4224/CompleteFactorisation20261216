module

public import PhysicalFiveScreenEpoch
public import OriginalPhysicalSetupCoverage
import all OriginalAuxiliaryPool
import all OriginalPhysicalSetupCoverage
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. Simultaneous main five-window and auxiliary recursive
supply on the original field tuple. A proper divisor returned during
initialization is an absorbing successful terminal outcome. -/
noncomputable section
namespace PhysicalFieldsSupply
open Filter Real Finset FifthIncoming FifthIncomingPublic FifthWindowCase
open FifthOwnRationalPopulation IntegerInputScales ActualFieldDegree
open FifthIncomingNormalization (M)
open OriginalAuxiliaryPool OriginalPhysicalSetupPool OriginalPhysicalSetupCoverage
open OriginalPhysicalSetupSelected (Seeds)
open AuxiliaryPrintedProfile AuxiliaryPrintedScales MainTopRecursiveInterface
open PrivateVirtualUniform (indicator indicator_nonneg)
open PrivateWindowMinimum (represented)
open MainPrivatePrintedEpochLimit (tiny)
open scoped Classical Topology BigOperators
open private one_mono from OriginalAuxiliaryPool
open private oneAdd from OriginalPhysicalSetupPool
open private poolAdd from OriginalPhysicalSetupCoverage
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000

def mainLoss {N n m : ℕ} (S : Seeds N n m) (deg : n+2=mainDegree N) (pos : 0<N) (a : FieldDraw) : Prop :=
  let A:=asInternal deg S.mainMonic S.mainIrreducible S.mainDegree S.mainBase
  MainPhysicalPrivateQuota.misses pos (KalaiOuterAcceptance.scale_covers N)
    (represented (MainFivePrivateClasses.mask A S.mainBase.form a.1 a.2.1 a.2.2)) tiny

def loss {N n m : ℕ} [NeZero N] (S : Seeds N n m) (deg : n+2=mainDegree N) (pos : 0<N)
    (a : FieldDraw) (as : List FieldDraw) : Prop :=
  match execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as with
  | .factor _ _ => False
  | .failed => True
  | .row _ => missing N S.auxBase.form as ∨ mainLoss S deg pos a

private theorem dominated {N n m : ℕ} [NeZero N] (S : Seeds N n m) (deg : n+2=mainDegree N) (pos : 0<N)
    (a : FieldDraw) (as : List FieldDraw) :
    indicator (loss S deg pos a as)≤ indicator (abort (N:=N) S.mainBase.form S.auxBase.form a as)+
      indicator (mainLoss S deg pos a) := by
  cases h : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as <;>
    by_cases u : mainLoss S deg pos a <;> by_cases v : missing N S.auxBase.form as <;> simp [loss,abort,h,indicator,u,v]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N] [Nontrivial (ZMod N)],Odd N → MainPrivateGenusLimit.Rough N →
    ∀n m : ℕ,∀(deg : n+2=mainDegree N),(m+2=degree d N)→
    ∀(S : Seeds N n m)(large : 64≤N.size)(sp : 0<ShortScorePhysicalWidth.sigma N),
    joined (originalSampler N large sp) (AuxiliaryActualRootLaw.sampler N large)
      (M N) (height d N) (n+2) (m+2) N.size (fun a as=>indicator (loss S deg (Nat.pos_of_ne_zero (NeZero.ne N)) a as))≤
        2*exp (-H N)+(D N)^(-2*B N)+1/16 := by
  have htop := AuxiliaryFieldGeometry.heightTop d constants.1
  filter_upwards [OriginalPhysicalSetupCoverage.actual rh grh,FifthOwnSource.prices,
    MainPhysicalPrivateQuota.epochInputs rh grh tiny (by norm_num [tiny]),
    htop.eventually_ge_atTop 32,htop.eventually AuxiliaryFieldGeometry.priceSmall] with N setup cutoff pri big small
  intro ne nontriv odd rough n m deg dm S large sp
  let pos:=Nat.pos_of_ne_zero (NeZero.ne N)
  let u:=originalSampler N large sp
  let v:=AuxiliaryActualRootLaw.sampler N large
  have env : 0<envSize (height d N) := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le big)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le big))))).trans_le
      (envLower rh big small)
  have init:=setup odd (fun q pr h=>rough q pr (h.trans cutoff.2.1)) n m deg dm S large sp
  have prv :=pri n pos deg odd rough S.mainBinary S.mainMonic S.mainIrreducible S.mainDegree S.mainBase large sp
  change one u (M N) (n+2) (fun a=>indicator (mainLoss S deg pos a))≤_ at prv
  let fail:=abort (N:=N) S.mainBase.form S.auxBase.form
  let P:=pool v (height d N) (m+2) N.size
  have each (a : FieldDraw) : P (fun as=>indicator (loss S deg pos a as))≤
      P (fun as=>indicator (fail a as))+indicator (mainLoss S deg pos a) := by
    have cmp:=pool_mono v (height d N) (m+2) N.size (dominated S deg pos a)
    rw [poolAdd,pool_const _ _ _ env] at cmp
    exact cmp
  have both := one_mono u (M N) (n+2) each
  rw [oneAdd] at both
  exact both.trans ((add_le_add init prv).trans_eq (by ring))
end PhysicalFieldsSupply
