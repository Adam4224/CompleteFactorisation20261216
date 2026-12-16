module

public import NativeProbeIdealTable
public import PhysicalOpenedMetadata

@[expose] public section

/-! Astra 6.2. Instantiate the finite ideal capped probe price on the
actual returned field tuple, under the two named prime-ideal inputs. -/
noncomputable section
namespace PhysicalProbeSourceLaw
open Real Filter NativeInitializedField NativeMixedLedger NativeProbeParameters NativeProbeKummer
open PublicFieldSquares ProbeExactLOTransfer NativeProbeIdealField NativeProbePrintedBudget
open PhysicalOpenedEpoch PhysicalOpenedMetadata PhysicalReturnedMain PhysicalReturnedSlots
open PhysicalNativeSetup NativeProbeCheckedFamily OriginalAuxiliaryPool OriginalPhysicalSetupPool
open OriginalPhysicalSetupSelected (Seeds)
open FifthWindowCase FifthIncoming FifthIncomingPublic AuxiliaryPrintedScales AuxiliaryPrintedProfile
open NativeProbeIdealTable
open FieldIncidences (Form)
open scoped Classical NumberField Topology BigOperators
set_option maxHeartbeats 4100000
set_option maxRecDepth 16500

def Sources (c : ℝ) : Prop := ∀ {N n : ℕ} (P : Proposal N n) (w : ℕ),Odd (n+2) →
    ProbeEffectiveWindow.threshold c 2≤prec P w → ∃β : Option ProbeExceptionalMass.Zero,
    (∀b : ProbeExceptionalMass.Zero,β=some b →
      1-(b:ℝ)<1/(4*((n+2).factorial:ℝ)*log ((NumberField.discr P.K).natAbs:ℝ)) →
      ∃E : IntermediateField ℚ P.K, Module.finrank ℚ E=2) ∧
    (∀(u : P.Kˣ) [Fact (Irreducible (quadratic u))],
      (QuotientGroup.mk u : SquareClass P.K)≠1 → (QuotientGroup.mk u : SquareClass P.K)∈Kept P →
      ∃zero, EndpointErrors (K:=P.K) (L:=Extension u) c (prec P w) β zero)

theorem price : ∀ᶠ N : ℕ in atTop,
    1/128+((N.size:ℝ)+1)*(N.size:ℝ)^8*exp (-(15/32)*(N.size:ℝ)^2)≤1/64 := by
  have top : Tendsto (fun N : ℕ=>(N.size:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp InputDegreeScale.sizeTop
  have limit:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9).comp top
  filter_upwards [limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/256)),top.eventually_ge_atTop 4]
    with N small big
  let b:ℝ:=N.size
  change b^9*exp (-b)<1/256 at small
  change 4≤b at big
  have dom : exp (-(15/32)*b^2)≤exp (-b) := exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right big (by linarith only [big] : 0≤b)])
  have pow : (b+1)*b^8≤2*b^9 := by
    have := mul_le_mul_of_nonneg_right (show b+1≤2*b by linarith only [big]) (pow_nonneg (show 0≤b by linarith only [big]) 8)
    linarith only [this]
  have bound:=mul_le_mul pow dom (exp_pos _).le (by positivity : 0≤2*b^9)
  change 1/128+(b+1)*b^8*exp (-(15/32)*b^2)≤1/64
  linarith only [bound,small]

theorem singleCap {N n : ℕ} (P : Proposal N n) (big : 64≤N.size) (dh : 2*(n+2)≤N.size)
    (height : ∀i,(P.form i).natAbs≤N) : NativeProbeIdealField.count P≤N.size^8 := by
  have d : n+2≤N.size:=by omega
  have eq : H P=HInteger (n+2) (NativeProbeParameters.D P) (G P) := by
    unfold H HInteger
    rw [NativeProbeOrderDiscriminant.exact_ceiling P,show n+2-1=n+1 by omega]
  unfold NativeProbeIdealField.count
  rw [eq]
  exact NativeProbeMetadata.printed_probes_le big d (NativeProbeDeterminantHeight.native_D_size P big d height)
    (NativeProbeOrderHeight.native_G_size P big dh height)

theorem actual {c : ℝ} (cp : 0<c) (src : Sources c) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N],∀ (n m : ℕ) (S : Seeds N n m) (dn : n+2=mainDegree N)
    (dm : m+2=ActualFieldDegree.degree d N) (a : FieldDraw) (as : List FieldDraw)
    (su : mainSupport N n a) (sa : ∀x∈as,auxSupport N m x) {f : Form (n+2)} {fs : List (Form (m+2))}
    (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs)),
    as.length=N.size → ∀ reserve : ℚ,
    let pool:=PhysicalOpenedEpoch.P S dm a as sa ran
    let xx:=PhysicalOpenedEpoch.X S dn a reserve
    let xm:=PhysicalOpenedEpoch.xm S dn a as su ran reserve
    PrivateVirtualUniform.prob (fun t : NativeProbeIdealTable.Tape pool xx xm=>
      NativeProbeRejectionTable.Bad (NativeProbeIdealTable.Good pool xx xm) (NativeProbeIdealTable.run pool xx xm t))≤1/64 := by
  filter_upwards [PhysicalOpenedMetadata.support,eventuallyWide c,price,InputDegreeScale.sizeTop.eventually_ge_atTop 64]
    with N geometry wide floor big
  intro nz n m S dn dm a as su sa f fs ran len reserve pool xx xm
  let empty : Probes (initializedPool pool) xx xm := ⟨fun _=>0,fun _ i=>Fin.elim0 i⟩
  have geo:=geometry n m S dn dm a as su sa ran len reserve empty
  have odd (j : FieldSlot pool.k) : Odd (NativeProbeIdealTable.level pool xx j+2) := by
    cases j with
    | none => change Odd (n+2);rw [dn];exact (ActualFieldDegree.rounding _).1
    | some j => change Odd (m+2);rw [dm];exact (ActualFieldDegree.rounding _).1
  let prop:=NativeProbeIdealTable.proposal pool xx xm
  let w:=NativeProbeIdealTable.width (N:=N) pool
  have chooseZero (j : FieldSlot pool.k) : ∃β,NativeProbeIdealField.Analytic (prop j) (w j) c β := by
    obtain ⟨β,h,g⟩:=src (prop j) (w j) (odd j) (wide (prop j) (w j))
    exact ⟨β,⟨odd j,wide (prop j) (w j),h,g⟩⟩
  choose β analytic using chooseZero
  have caps (j : FieldSlot pool.k) : NativeProbeIdealTable.count pool xx xm j≤N.size^8 :=
    singleCap (prop j) big (geo.1 j) (geo.2 j)
  exact (NativeProbeIdealTable.bad_price (N:=N) (P:=pool) (X:=xx) (xm:=xm) cp (β:=β) analytic len.le caps).trans floor
end PhysicalProbeSourceLaw
#print axioms PhysicalProbeSourceLaw.actual
