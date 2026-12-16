module

public import LateOriginalSetupFloor
public import LateOpenedProbeOriginal

@[expose] public section

/-! Astra 6.2. The certified success contribution on the original
limiting main and auxiliary draws, the actual probe tape, and the
subsequent private-class, search and marked-matrix coins. -/
noncomputable section
namespace LateOriginalFactorRate
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open NativeLateMainJointLaw (Tape law accepted)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (AuxDraw)
open LateOpenedProbePayoff (Data netFloor)
open LateUniformOpenedProbes (trip)
open OriginalPhysicalSetupPool (physical)
open MainPrivateGenusLimit (Rough squareMapCard)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open FastEllipticTargetOnly (TargetTriples)
open NativeMixedLedger (FieldSlot)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxRecDepth 22400
set_option maxHeartbeats 7800000
set_option synthInstance.maxSize 6000

section Program
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
    (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v)))
    (widths : ∀i : FieldSlot (u*v).size,NativeMixedPrepared.Family.width (N:=(u*v)) i≤LateUniformProbeFamily.width (u*v))
    (z : {z : Tape // z∈(law k (u*v) (M (u*v)) (n+2) large env).support})
    (aux : Fin (u*v).size→AuxDraw k (u*v) m jp pool)

def opened (a : accepted (N:=(u*v)) S.base.form z.val) : Data k (u*v) n m :=
  ⟨S,T,large,jp,env,pool,z,aux,a,widths⟩

def pay : ℝ :=
  if a : accepted (N:=(u*v)) S.base.form z.val then
    LateOpenedProbePayoff.mean (u:=u) (v:=v) (opened S T large jp env pool widths z aux a)
  else match physical (N:=(u*v)) S.base.form (trip z.val) with
    | .factor _ _ => 1
    | _ => 0

def mass :=
  let P:=law k (u*v) (M (u*v)) (n+2) large env
  let Q:=LateAuxiliaryTupleLaw.actual (j:=k) (N:=u*v) (m:=m) jp pool (u*v).size
  (LateAuxiliaryTupleLaw.supported P).mean (fun x=>Q.mean (pay S T large jp env pool widths x))

theorem nonnegative : 0≤pay S T large jp env pool widths z aux := by
  unfold pay
  split
  · rename_i acc
    exact LateOpenedProbePayoff.mean_nonnegative _
  · cases physical (N:=(u*v)) S.base.form (trip z.val) <;> norm_num
end Program

theorem setupContribution {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : TargetTriples c)
    (probePos : 0<cProbe) (source : PhysicalProbeSourceLaw.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → ∀n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀(S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    ∃widths,netFloor (u*v)*(7/8)≤mass S T large jp env pool widths := by
  filter_upwards [LateOriginalSetupFloor.actual late rh grh,
    LateOpenedProbePayoff.original late rh grh lpp cp models probePos source,
    PhysicalPrintedProbeWidths.widths] with N core probes widths
  intro odd rough u v hu hv nz eq
  subst N
  intro cop n m dn dm S T large jp env pool
  let N := u*v
  have pos : 0<N:=KalaiCompositeRow.positive
  let geo:=@widths N.size
  refine ⟨geo,?_⟩
  have s0 : 0≤netFloor N := by
    unfold netFloor LateOpenedProbeMask.netFloor
    exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have calcBound:=core pos odd rough n m dn dm S T large jp env pool
    (pay S T large jp env pool geo) (netFloor N) s0 (nonnegative S T large jp env pool geo) (by
      intro z main aux use
      unfold pay
      rw [dif_pos main.1]
      exact probes odd rough u v rfl cop n m dn dm (opened S T large jp env pool geo z aux main.1) use (fun _ _=>main.2))
  exact calcBound

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : PublishedTriples c)
    (probePos : 0<cProbe) (source : PhysicalProbeSourceLaw.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → ∀n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀(S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    ∃widths,1/(5*(squareMapCard (u*v):ℝ))≤mass S T large jp env pool widths := by
  filter_upwards [setupContribution late rh grh lpp cp models.target probePos source] with N fixed
  intro odd rough u v hu hv nz eq
  subst N
  intro cop n m dn dm S T large jp env pool
  obtain ⟨geo,calcBound⟩:=fixed odd rough u v rfl cop n m dn dm S T large jp env pool
  refine ⟨geo,?_⟩
  let N:=u*v
  have pos : 0<N:=KalaiCompositeRow.positive
  have K0 : 0<(squareMapCard N:ℝ):=Nat.cast_pos.mpr (MainPrivateGenusLimit.squareMapCard_positive pos)
  have comparison : 1/(5*(squareMapCard N:ℝ))≤netFloor N*(7/8) := by
    unfold netFloor LateOpenedProbeMask.netFloor
    calc
      _ = (1/5:ℝ)/(squareMapCard N:ℝ) := by field_simp [K0.ne']
      _ ≤ ((1-1/64:ℝ)*(7/8)/4)/(squareMapCard N:ℝ) := div_le_div_of_nonneg_right (by norm_num) K0.le
      _ = _ := by
        field_simp [K0.ne'] <;> ring
  exact comparison.trans calcBound
end LateOriginalFactorRate
set_option linter.hashCommand false in
#print axioms LateOriginalFactorRate.original
