module

public import BitYProbeCountReady
public import BitYFamilyRate
public import BitYFamilyAdapter

@[expose] public section

/-! The only input cost hypotheses for the report and family are now
finite-domain lookups in resident tables and coefficient oracles.
There is no separate hypothesis on the behavior or cost of the prime
test, dense roots or probe report. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFamily
open NativeInitializedField (Proposal)
open LateUniformProbeFamily (width)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateOpenedFamilyBudget (levels)
open LateOpenedProbePayoff (Data)
open LateAuxiliarySchedule (fieldDegree)
open FifthWindowCase (mainDegree)
open Filter IntegerInputScales
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000

variable {N m : ℕ} {n : FieldSlot m → ℕ}
  (P : ∀ i, Proposal N (n i)) (F : ∀ i, FieldIncidences.Form (n i+2))
  (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
  (cert : ∀ i, a i = numbers (P i) (width N)) (ok : Correct) (A : ℕ)

def Tables (d p f y : T) (L K : ℕ) :=
  ∀ i, ∃ u v z,
    Call d (slot i) (num (n i)) L ∧ Call p (slot i) u L ∧
    Call f (slot i) v L ∧ Call y (slot i) z L ∧ RNumbers (a i) z ∧
    ∀ j, Call v (num j.val) (integer (F i j)) K

theorem installed_ready (installed : reportProgram=reportCode)
    {N n w A K B L : ℕ} {P : Proposal N n} {correct : Correct}
    {F : FieldIncidences.Form (n+2)} {same : F=P.form}
    {a : ProbeNumbers} {h : BitIntegerProbeCursor.Exact P w a} {p f y ρ : T}
    (hy : RNumbers a y)
    (cost : ∀ i, Call f (num i.val) (integer (F i)) K)
    (bound : ∀ i, (F i).natAbs.size ≤ B)
    (le : reportFee N n a.precision A K B (rawFee N n a.precision) ≤ L) :
    ReportReady P w correct A F same a h p f y ρ L := by
  intro bits u init
  rw [installed] at init
  exact receipt hy cost bound le bits u init

theorem resident (installed : reportProgram=reportCode) {d p f y : T} {L K V : ℕ}
    (h : Tables F a d p f y L K)
    (bound : ∀ i j, ((P i).form j).natAbs ≤ N)
    (le : ∀ i, reportFee N (n i) (a i).precision A K N.size
      (rawFee N (n i) (a i).precision) ≤ V) :
    Resident P F same a cert ok A d p f y L V := by
  intro i
  obtain ⟨u,v,z,hd,hp,hf,hy,hz,get⟩ := h i
  refine ⟨u,v,z,hd,hp,hf,hy,hz,fun _ => installed_ready installed hz get ?_ (le i)⟩
  intro j
  rw [same i]
  exact Nat.size_le_size (bound i j)

theorem family_rate (installed : reportProgram=reportCode)
    {k : ℕ} (late : 15≤k) (C p D₀ q₀ L j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (A : ℕ)
      (F : (i : FieldSlot N.size) → FieldIncidences.Form (levels n m i+2))
      (a : FieldSlot N.size → ProbeNumbers)
      (same : ∀ i,F i=(D.P i).form)
      (cert : ∀ i,a i=numbers (D.P i) (width N))
      (ok : Correct) (d p' f y : T),
      A ≤ C*(N.size+1)^p →
      Tables F a d p' f y (L*(N.size+1)^j) (D₀*(N.size+1)^q₀) →
      ∀ (ρ : T) (bits : List Bool), ∃ v z,
        Within (driver reportProgram) (env reportProgram ρ N N.size d p' f y A bits) v z ∧
        RRun (Lookups (Q D.P) (access N.size+15))
          (BitProbePaidCursor.family D.P F same a cert ok A bits) v ∧
        (z:ℝ) ≤ Real.exp ((1/2)*H N) := by
  obtain ⟨V,t,fees⟩ := receipt_poly C p D₀ q₀
  have late' : 12≤k := by omega
  filter_upwards [BitYFamily.rate late C p V t L j,
    LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le]
    with N bound hm ha dm da
  intro inst n m dn du D A F a same cert ok d p f y addr tables
  have coeff (i : FieldSlot N.size) : ∀ j, ((D.P i).form j).natAbs≤N := by
    intro j
    cases i with
    | none => exact hm n dn D.main D.large D.env D.z.val D.z.property j
    | some l => exact ha m du D.auxSeed D.positiveBits D.auxEnv (D.aux l).val (D.aux l).property j
  apply bound n m dn du D A F a same cert ok d p f y addr
  apply resident D.P F same a cert ok A installed tables coeff
  intro i
  have dh : 2*(levels n m i+2)≤N.size := by
    cases i with
    | none => change 2*(n+2)≤N.size; rw [dn]; exact dm
    | some _ => change 2*(m+2)≤N.size; rw [du]; exact da
  have ht : (a i).precision ≤ N.size^7 := by
    rw [cert i]
    obtain ⟨_,_,_,prec,_,_⟩ := RoughReachedSetupData.numbers_exact (D.P i) (width N)
    exact prec.le.trans (PhysicalProbePrecisionBound.precisionBound (D.P i) (width N)
      D.large dh (coeff i) le_rfl)
  exact fees _ _ _ _ _ _ (by omega) ht addr le_rfl le_rfl

end BitYProbeCount
#print axioms BitYProbeCount.family_rate
