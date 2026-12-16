module

public import BalancedPrimeSquareOriginal
public import PhysicalOpenedTargetElliptic

@[expose] public section

/-! Astra 6.2. Integrate the actual searched continuation over original fields and returned probes for an arbitrary admissible rough split. -/
noncomputable section
namespace PhysicalOriginalFactorMass
open Filter Real
open PhysicalOpenedEpoch PhysicalProbePayoff PhysicalProbeSourceLaw
open PhysicalReturnedMain PhysicalReturnedSlots NativeProbeCheckedFamily PhysicalNativeSetup
open OriginalPhysicalSetupSelected (Seeds)
open OriginalAuxiliaryPool OriginalPhysicalSetupPool FifthWindowCase FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryPrintedProfile MainPrivateGenusLimit ActualFieldDegree
open NativeProbeIdealTable PrivateVirtualUniform Finset
open FieldIncidences (Form)
open NativeMixedLedger PrivateAddressedSlots
open scoped Classical Topology BigOperators
set_option maxRecDepth 23000
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6000

structure ProbeDraw {N : ℕ} (P : Pool N) (X : Context N) (xm : PhysicalRetainedLedger.admissible X) where
  tape : Type
  finite : Fintype tape
  live : Nonempty tape
  run : tape→Option (NativeProbeIdealTable.Tuple P X xm)
attribute [instance] ProbeDraw.finite ProbeDraw.live

abbrev ProbeSampler := ∀{N : ℕ}(P : Pool N)(X : Context N)(xm : PhysicalRetainedLedger.admissible X),ProbeDraw P X xm

section Law
variable {u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
  (S : Seeds (u*v) n m) (dn : n+2=mainDegree (u*v)) (dm : m+2=degree d (u*v))
  (reserve : ℚ) (draw : ProbeSampler) (a : FieldDraw) (as : List FieldDraw)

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
        let exp:=draw pool xx xm
        average (fun t : exp.tape=>outcome S dn dm a as su sa ran reserve (exp.run t))
      else 0
    else 0
end Law

def priced (draw : ProbeSampler) (N : ℕ) : Prop := ∀ [NeZero N],∀ (n m : ℕ) (S : Seeds N n m) (dn : n+2=mainDegree N)
    (dm : m+2=degree d N) (a : FieldDraw) (as : List FieldDraw)
    (su : mainSupport N n a) (sa : ∀x∈as,auxSupport N m x) {f : Form (n+2)} {fs : List (Form (m+2))}
    (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs)),
    as.length=N.size → ∀ reserve : ℚ,
    let pool:=PhysicalOpenedEpoch.P S dm a as sa ran
    let xx:=PhysicalOpenedEpoch.X S dn a reserve
    let xm:=PhysicalOpenedEpoch.xm S dn a as su ran reserve
    let exp:=draw pool xx xm
    PrivateVirtualUniform.prob (fun t : exp.tape=>NativeProbeRejectionTable.Bad (NativeProbeIdealTable.Good pool xx xm) (exp.run t))≤1/64

theorem sharp (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct : ℝ} (tp : 0<ct)
    (lenstra : FastEllipticTargetOnly.TargetTriples ct) (reserve : ℚ) (rp : 0<reserve)
    (draw : ProbeSampler) (price : ∀ᶠ N : ℕ in atTop,priced draw N) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → 0<u*v → ¬(u*v).Prime →
    ∀(n m : ℕ)(S : Seeds (u*v) n m)(dn : n+2=mainDegree (u*v)) (dm : m+2=degree d (u*v))
      (large : 64≤(u*v).size) (sp : 0<ShortScorePhysicalWidth.sigma (u*v)),
    (441/2048:ℝ)/(squareMapCard (u*v):ℝ)≤PhysicalOriginalEpochLaw.J (n:=n) (m:=m) large sp (pay S dn dm reserve draw) := by
  filter_upwards [PhysicalOpenedTargetElliptic.original rh grh lpp tp lenstra reserve rp 10,PhysicalOpenedMetadata.actual,
    PhysicalOriginalEpochFloor.original rh grh,price] with N win md join prob
  intro odd rough u v hu hv nz eq cop pos nc n m S dn dm large sp
  subst N
  have up:=hu.out
  have vp:=hv.out
  haveI : Fact (1<u*v):=⟨lt_of_lt_of_le (by omega : 1<u) (Nat.le_mul_of_pos_right _ (by omega))⟩
  let K:ℝ:=squareMapCard (u*v)
  have k1 : 1≤K:=Nat.one_le_cast.mpr (squareMapCard_positive pos)
  let s:ℝ:=(1/K)*(1/4)
  let a0:=s*(1-1/64)
  have s0 : 0≤s:=by dsimp only [s];positivity
  have inv : 1/K≤1:=by simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one k1
  have s1 : s≤1:=(mul_le_mul_of_nonneg_right inv (by norm_num : (0:ℝ)≤1/4)).trans (by norm_num)
  have result:=join odd rough n m dn dm S large sp a0 (mul_nonneg s0 (by norm_num)) (pay S dn dm reserve draw)
  have payBound : (441/2048:ℝ)/K≤a0*(7/8) := by
    apply le_of_eq
    dsimp only [a0,s]
    ring
  apply le_trans payBound
  apply result
  intro a su as len sa
  unfold pay
  split
  next _ _ ran => exact ⟨by norm_num,fun _=>by dsimp only [a0];linarith only [s1,s0]⟩
  next ran => exact ⟨le_refl _,fun no=>False.elim (no (by simp only [PhysicalFieldsSupply.loss,ran]))⟩
  next f fs ran =>
    rw [dif_pos su,dif_pos sa]
    let pool:=PhysicalOpenedEpoch.P S dm a as sa ran
    let xx:=PhysicalOpenedEpoch.X S dn a reserve
    let xm:=PhysicalOpenedEpoch.xm S dn a as su ran reserve
    let run:=draw pool xx xm
    let val:=outcome S dn dm a as su sa ran reserve
    have nn (t):=nonnegative S dn dm a as su sa ran reserve (run.run t)
    refine ⟨div_nonneg (sum_nonneg (fun t _=>nn t)) (Nat.cast_nonneg _),?_⟩
    intro good
    apply onReturns run.run (NativeProbeIdealTable.Good pool xx xm) val s (1/64) s0 nn
    · intro _ table _ usable
      let rows:=probes pool xx xm table
      have «meta»:=md n m S dn dm a as su sa ran len reserve rows (counts S dn dm a as su sa ran reserve table)
      have rate:=win odd rough u v rfl cop pos nc S dn dm a as su sa ran good rows «meta» (drawn pool xx xm table)
        ((separates pool xx xm table).mp usable)
      dsimp only [pool,xx,xm] at usable
      simpa only [val,outcome,dif_pos usable] using! rate
    · exact prob n m S dn dm a as su sa ran len reserve

theorem fromTarget (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct : ℝ} (tp : 0<ct)
    (lenstra : FastEllipticTargetOnly.TargetTriples ct) (reserve : ℚ) (rp : 0<reserve)
    (draw : ProbeSampler) (price : ∀ᶠ N : ℕ in atTop,priced draw N) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → 0<u*v → ¬(u*v).Prime →
    ∀(n m : ℕ)(S : Seeds (u*v) n m)(dn : n+2=mainDegree (u*v)) (dm : m+2=degree d (u*v))
      (large : 64≤(u*v).size) (sp : 0<ShortScorePhysicalWidth.sigma (u*v)),
    1/(5*(squareMapCard (u*v):ℝ))≤PhysicalOriginalEpochLaw.J (n:=n) (m:=m) large sp (pay S dn dm reserve draw) := by
  filter_upwards [sharp rh grh lpp tp lenstra reserve rp draw price] with N bound
  intro odd rough u v hu hv nz eq cop pos nc n m S dn dm large sp
  have k0 : 0<(squareMapCard (u*v):ℝ):=Nat.cast_pos.mpr (squareMapCard_positive pos)
  calc _ = (1/5:ℝ)/(squareMapCard (u*v):ℝ) := by ring
       _ ≤ _ := (div_le_div_of_nonneg_right (by norm_num : (1/5:ℝ)≤441/2048) k0.le).trans
         (bound odd rough u v eq cop pos nc n m S dn dm large sp)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct cs : ℝ} (tp : 0<ct) (cp : 0<cs)
    (lenstra : FastEllipticWeightedSource.WeightedClasses ct cs) (reserve : ℚ) (rp : 0<reserve)
    (draw : ProbeSampler) (price : ∀ᶠ N : ℕ in atTop,priced draw N) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → 0<u*v → ¬(u*v).Prime →
    ∀(n m : ℕ)(S : Seeds (u*v) n m)(dn : n+2=mainDegree (u*v)) (dm : m+2=degree d (u*v))
      (large : 64≤(u*v).size) (sp : 0<ShortScorePhysicalWidth.sigma (u*v)),
    1/(5*(squareMapCard (u*v):ℝ))≤PhysicalOriginalEpochLaw.J (n:=n) (m:=m) large sp (pay S dn dm reserve draw) := by
  obtain ⟨ep,models⟩:=EllipticWeightedTriples.published tp cp lenstra
  exact fromTarget rh grh lpp ep models.1 reserve rp draw price

end PhysicalOriginalFactorMass
#print axioms PhysicalOriginalFactorMass.sharp
#print axioms PhysicalOriginalFactorMass.fromTarget
#print axioms PhysicalOriginalFactorMass.original
