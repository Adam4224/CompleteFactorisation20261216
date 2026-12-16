module

public import BalancedPrimeSquareEpoch
public import PhysicalProbePayoff
public import PhysicalProbeSourceLaw

@[expose] public section

/-! Astra 6.2. Original field initialization followed by the actual
finite capped prime/root-address experiment and the marked epoch, on
large balanced p*q². Failed or unseparated probe returns contribute
zero to the certified success mass. -/
noncomputable section
namespace BalancedPrimeSquareOriginal
open Filter Real BalancedPrimeSquare BalancedPrimeSquareEpoch
open PhysicalOpenedEpoch PhysicalProbePayoff PhysicalProbeSourceLaw
open PhysicalReturnedMain PhysicalReturnedSlots NativeProbeCheckedFamily PhysicalNativeSetup
open OriginalPhysicalSetupSelected (Seeds)
open OriginalAuxiliaryPool OriginalPhysicalSetupPool FifthWindowCase FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryPrintedProfile MainPrivateGenusLimit ActualFieldDegree
open NativeProbeIdealTable PrivateVirtualUniform Finset
open FieldIncidences (Form)
open scoped Classical Topology BigOperators
set_option maxRecDepth 23000
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6000

section Law
variable {u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
  (S : Seeds (u*v) n m) (dn : n+2=mainDegree (u*v)) (dm : m+2=degree d (u*v))
  (reserve : ℚ) (a : FieldDraw) (as : List FieldDraw)

def pay : ℝ :=
  match ran : execute (physical (N:=u*v) S.mainBase.form) (physical (N:=u*v) S.auxBase.form) a as with
  | .factor _ _ => 1
  | .failed => 0
  | .row (_f,_fs) =>
    if su : mainSupport (u*v) n a then
      if sa : ∀x∈as,auxSupport (u*v) m x then
        let pool:=PhysicalOpenedEpoch.P S dm a as sa ran
        let xx:=PhysicalOpenedEpoch.X S dn a reserve
        let xm:=PhysicalOpenedEpoch.xm S dn a as su ran reserve
        average (fun t : NativeProbeIdealTable.Tape pool xx xm=>
          outcome S dn dm a as su sa ran reserve (NativeProbeIdealTable.run pool xx xm t))
      else 0
    else 0
end Law

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct cs : ℝ} (tp : 0<ct) (cp : 0<cs)
    (lenstra : FastEllipticWeightedSource.WeightedClasses ct cs)
    {c : ℝ} (cpos : 0<c) (chebotarev : Sources c) (reserve : ℚ) (rp : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (p q : ℕ),p*q^2=N → ∀h : Input p q,
    letI : Fact (2<p) := ⟨ppos h⟩
    letI : Fact (2<q^2) := ⟨qpos h⟩
    letI : NeZero (p*q^2) := ⟨(pos h).ne'⟩
    ∀(n m : ℕ)(S : Seeds (p*q^2) n m)(dn : n+2=mainDegree (p*q^2)) (dm : m+2=degree d (p*q^2))
      (large : 64≤(p*q^2).size) (sp : 0<ShortScorePhysicalWidth.sigma (p*q^2)),
    (1/1024:ℝ)≤PhysicalOriginalEpochLaw.J (n:=n) (m:=m) large sp (pay S dn dm reserve) := by
  filter_upwards [BalancedPrimeSquareEpoch.returned rh grh lpp tp cp lenstra reserve rp,
    PhysicalProbeSourceLaw.actual cpos chebotarev,PhysicalOriginalEpochFloor.original rh grh] with N win prob join
  intro p q eq h
  letI : Fact (2<p) := ⟨ppos h⟩
  letI : Fact (2<q^2) := ⟨qpos h⟩
  letI : NeZero (p*q^2) := ⟨(pos h).ne'⟩
  intro n m S dn dm large sp
  subst N
  haveI : Fact (1<p*q^2) := ⟨(lt_of_lt_of_le (by have := ppos h; omega : 1<p) (Nat.le_mul_of_pos_right _ (Nat.pow_pos h.qp.pos)))⟩
  have odd := (arithmetic h).1
  let u:ℝ:=(1/768)*(1-1/64)
  have result:=join odd (rough h) n m dn dm S large sp u (by norm_num [u]) (pay S dn dm reserve)
  apply le_trans (show (1/1024:ℝ)≤u*(7/8) by norm_num [u])
  apply result
  intro a su as len sa
  unfold pay
  split
  next _ _ ran =>
    exact ⟨by norm_num,fun _=>by norm_num [u]⟩
  next ran =>
    exact ⟨le_refl _,fun no=>False.elim (no (by simp only [PhysicalFieldsSupply.loss,ran]))⟩
  next f fs ran =>
    rw [dif_pos su,dif_pos sa]
    let pool:=PhysicalOpenedEpoch.P S dm a as sa ran
    let xx:=PhysicalOpenedEpoch.X S dn a reserve
    let xm:=PhysicalOpenedEpoch.xm S dn a as su ran reserve
    let go:=NativeProbeIdealTable.run pool xx xm
    let val:=outcome S dn dm a as su sa ran reserve
    have nn (t):=nonnegative S dn dm a as su sa ran reserve (go t)
    refine ⟨div_nonneg (sum_nonneg (fun t _=>nn t)) (Nat.cast_nonneg _),?_⟩
    intro good
    haveI (j : NativeMixedLedger.FieldSlot pool.k) : Nonempty (NativeProbeIdealTable.FieldTape pool xx xm j) := by
      letI : Nonempty (NativeProbeIdealField.Block (NativeProbeIdealTable.proposal pool xx xm j)
        (NativeProbeIdealTable.width pool j)) := NativeProbeIdealField.blocks_live _ _
      exact inferInstance
    apply onReturns go (NativeProbeIdealTable.Good pool xx xm) val (1/768) (1/64) (by norm_num) nn
    · intro _ table _ usable
      have rate:=win p q rfl h n m S dn dm a as su sa ran len good (probes pool xx xm table)
        (counts S dn dm a as su sa ran reserve table) (drawn pool xx xm table) ((separates pool xx xm table).mp usable)
      dsimp only [val,outcome]
      split
      · exact rate
      · rename_i denied
        exact (denied usable).elim
    · exact prob n m S dn dm a as su sa ran len reserve
end BalancedPrimeSquareOriginal
#print axioms BalancedPrimeSquareOriginal.original
