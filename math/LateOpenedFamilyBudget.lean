module

public import LateOpenedFieldColumns

@[expose] public section

/-! Astra 6.2. Count the columns of one physical limiting field tuple from its own laws, including every auxiliary slot and the actual determinant and probe counts. -/
noncomputable section
namespace LateOpenedFamilyBudget
open Filter Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeMixedLedger NativeInitializedField LateAuxiliarySchedule LateOpenedFieldColumns
open NativeLateMainJointLaw (Tape)
open FiniteExpectation OriginalFieldLaw
open scoped Classical Topology
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def levels {s : ℕ} (n m : ℕ) : FieldSlot s→ℕ
  | none=>n
  | some _=>m

def proposals {N s n m : ℕ} (main : Proposal N n) (aux : Fin s→Proposal N m) :
    (i : FieldSlot s)→Proposal N (levels n m i)
  | none=>main
  | some j=>aux j

def fromMain {k N n : ℕ} (S : Seed N n (M N)) (large : 64≤N.size) (env : 0<envSize (M N))
    (z : {z : Tape // z∈(NativeLateMainJointLaw.law k N (M N) (n+2) large env).support}) :=
  ofDraw S z.val (mem_product.mp (mem_sigma.mp z.property).1).1 (mem_product.mp (mem_sigma.mp z.property).1).2

abbrev AuxDraw (k N m : ℕ) (jp : 0<N.size) (env : 0<envSize (fieldHeight k N)) :=
  {z : Tape // z∈(joint (PhysicalUnmarkedLaw.rational (fieldHeight k N) env)
    (fun _=>NativeAuxiliarySamplerLaw.coeff m N jp)).support}

def fromAux {k N n : ℕ} (S : Seed N n (fieldHeight k N)) (jp : 0<N.size) (env : 0<envSize (fieldHeight k N))
    (z : AuxDraw k N n jp env) :=
  ofDraw S z.val (mem_product.mp (mem_sigma.mp z.property).1).1 (mem_product.mp (mem_sigma.mp z.property).1).2

theorem raw {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀n m : ℕ,
    n+2=mainDegree N → m+2=fieldDegree k N →
    ∀(S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (z : {z : Tape // z∈(NativeLateMainJointLaw.law k N (M N) (n+2) large env).support})
    (v : Fin N.size→AuxDraw k N m jp pool),
    let native:=proposals (fromMain S large env z) (fun i=>fromAux T jp pool (v i))
    ∀probes : (i : FieldSlot N.size)→Fin (count (native i))→SignedCertificates.Probe (native i).f,
    let F:=family native probes
    0<LatePrivateColumnBudget.pages F k ∧
      (LatePrivateColumnBudget.pages F k:ℝ)≤Real.exp ((base k+reserve k/16)*H N) := by
  have late' : 12≤k := by omega
  filter_upwards [LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le,
    LatePrivateColumnBudget.actual late'] with N hm ha dm da bound
  intro n m dn du S T large jp env pool z v native probes F
  apply bound N.size F le_rfl
  · intro a
    cases a with
    | none=>change 2*(n+2)≤N.size;rw [dn];exact dm
    | some i=>change 2*(m+2)≤N.size;rw [du];exact da
  · intro a t
    cases a with
    | none => exact hm n dn S large env z.val z.property t
    | some i => exact ha m du T jp pool (v i).val (v i).property t
  · intro a; rfl
  · intro a; rfl

theorem actual {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀n m : ℕ,
    n+2=mainDegree N → m+2=fieldDegree k N →
    ∀(S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (z : {z : Tape // z∈(NativeLateMainJointLaw.law k N (M N) (n+2) large env).support})
    (v : Fin N.size→AuxDraw k N m jp pool),
    (∀i,(v i).val.2=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (m+2) (v i).val.2)) →
    let native:=proposals (fromMain S large env z) (fun i=>fromAux T jp pool (v i))
    ∀probes : (i : FieldSlot N.size)→Fin (count (native i))→SignedCertificates.Probe (native i).f,
    let F:=family native probes
    0<LatePrivateColumnBudget.pages F k ∧
      (LatePrivateColumnBudget.pages F k:ℝ)≤Real.exp ((base k+reserve k/16)*H N) := by
  filter_upwards [raw late] with N bound
  intro n m dn du S T large jp env pool z v _word
  exact bound n m dn du S T large jp env pool z v

end LateOpenedFamilyBudget
set_option linter.hashCommand false in
#print axioms LateOpenedFamilyBudget.actual
