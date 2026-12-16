module

public import LatePrivateColumnBudget
public import LateInternalNormArguments
public import LateAuxiliaryExecutionArithmetic
public import NativeAuxiliarySamplerLaw
public import NativeProbeCheckedFamily

@[expose] public section

/-! Astra 6.2. Initialize each limiting main and auxiliary proposal from its own form, prime, offset, and coefficient word; compute the determinant and probe metadata of that family before private marking. -/
noncomputable section
namespace LateOpenedFieldColumns
open Filter Finset Real FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule NativeInitializedField NativeMixedLedger
open FieldIncidences (Form)
open FiniteExpectation OriginalFieldLaw
open NativeLateMainJointLaw (Tape)
open scoped Classical Topology BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 6600000

structure Seed (N n m : ℕ) where
  binary : Polynomial (ZMod 2)
  monic : binary.Monic
  irreducible : Irreducible binary
  degree : binary.natDegree=n+2
  base : BaseFamily N n m binary

def ofDraw {N n m : ℕ} (S : Seed N n m) (z : Tape) (Q : z.1.1∈fieldPrimes m) (r : z.1.2∈offsets m) :
    Proposal N n where
  Q := z.1.1
  r := z.1.2
  base := S.base.form z.1.1 z.1.2
  tape := z.2
  anchor := (S.base.valid _ Q _ r).2.2.2.1
  binary := by rw [show baseForm 2 (S.base.form z.1.1 z.1.2)=S.binary from (S.base.valid _ Q _ r).2.2.2.2];exact S.irreducible
  binaryMonic := by rw [show baseForm 2 (S.base.form z.1.1 z.1.2)=S.binary from (S.base.valid _ Q _ r).2.2.2.2];exact S.monic
  binaryDegree := by rw [show baseForm 2 (S.base.form z.1.1 z.1.2)=S.binary from (S.base.valid _ Q _ r).2.2.2.2];exact S.degree

def count {N n : ℕ} (p : Proposal N n) := NativeProbePrintedBudget.printedCount N.size (n+2) (NativeProbeParameters.H p)

def family {N s : ℕ} {n : FieldSlot s→ℕ} (p : (i : FieldSlot s)→Proposal N (n i))
    (probes : (i : FieldSlot s)→Fin (count (p i))→SignedCertificates.Probe (p i).f) : Family N s where
  level := n
  proposal := p
  bad := fun i=>NativeProbeParameters.bad (p i)
  probeCount := fun i=>count (p i)
  probes := probes

theorem main {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
    ∀(S : Seed N n (M N)) (large : 64≤N.size) (env : 0<envSize (M N))
    (z : Tape) (hz : z∈(NativeLateMainJointLaw.law k N (M N) (n+2) large env).support),
    let member := Finset.mem_product.mp (Finset.mem_sigma.mp hz).1
    ∀i,((ofDraw S z member.1 member.2).form i).natAbs≤N := by
  filter_upwards [LateInternalNormArguments.executionHeight late] with N height
  intro n dn S large env z hz member i
  have data:=LateInternalNormArguments.actualSupport (k:=k) large env z hz
  exact height dn S.base _ member.1 _ member.2 _ (LateInternalNormArguments.decoded (n+2) data.2) i

theorem auxSupport {n N : ℕ} (jp : 0<N.size) (xs : List (Option ℤ))
    (hx : xs∈(NativeAuxiliarySamplerLaw.coeff n N jp).support) :
    AuxiliaryExecutedHeight.Supported N xs := by
  have allowed:= (LateInternalNormArguments.vectorSupport (Nat.pow_pos (by decide)) jp (n+2) xs hx).2
  intro i
  unfold drawCoordinate
  cases e : xs[i]? with
  | none => simp
  | some z =>
    have b:=allowed z (List.mem_of_getElem? e)
    cases z with
    | none => simp
    | some a => exact b

private theorem auxDecoded {N : ℕ} (d : ℕ) {xs : List (Option ℤ)} (good : AuxiliaryExecutedHeight.Supported N xs) :
    AuxiliaryExecutedHeight.Supported N (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)) := by
  intro i
  by_cases h : i<d
  · have coord := FifthSourceIdealPair.listCoordinate (PhysicalFiniteSampler.decode d xs) (⟨i,h⟩ : Fin d)
    rw [show i=(⟨i,h⟩ : Fin d).val from rfl,coord]
    exact good i
  · simp [drawCoordinate,VectorCoefficientLaw.listed,List.getElem?_ofFn,h]

theorem auxiliaryRaw {k : ℕ} (late : 12≤k) : ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=fieldDegree k N →
    ∀(S : Seed N n (fieldHeight k N)) (jp : 0<N.size) (env : 0<envSize (fieldHeight k N))
    (z : Tape) (hz : z∈(joint (PhysicalUnmarkedLaw.rational (fieldHeight k N) env)
      (fun _=>NativeAuxiliarySamplerLaw.coeff n N jp)).support),
    let member := Finset.mem_product.mp (Finset.mem_sigma.mp hz).1
    ∀i,((ofDraw S z member.1 member.2).form i).natAbs≤N := by
  filter_upwards [LateAuxiliaryExecutionArithmetic.coefficients late] with N height
  intro n dn S jp env z hz member i
  have bounded:=auxDecoded (n+2) (auxSupport jp z.2 (mem_sigma.mp hz).2)
  exact height dn S.base _ member.1 _ member.2 _ bounded i

theorem auxiliary {k : ℕ} (late : 12≤k) : ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=fieldDegree k N →
    ∀(S : Seed N n (fieldHeight k N)) (jp : 0<N.size) (env : 0<envSize (fieldHeight k N))
    (z : Tape) (hz : z∈(joint (PhysicalUnmarkedLaw.rational (fieldHeight k N) env)
      (fun _=>NativeAuxiliarySamplerLaw.coeff n N jp)).support)
    (_word : z.2=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) z.2)),
    let member := Finset.mem_product.mp (Finset.mem_sigma.mp hz).1
    ∀i,((ofDraw S z member.1 member.2).form i).natAbs≤N := by
  filter_upwards [auxiliaryRaw late] with N bound
  intro n dn S jp env z hz _word _member i
  exact bound n dn S jp env z hz i

end LateOpenedFieldColumns
set_option linter.hashCommand false in
#print axioms LateOpenedFieldColumns.main
set_option linter.hashCommand false in
#print axioms LateOpenedFieldColumns.auxiliary
