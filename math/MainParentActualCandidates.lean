module

public import MainParentChildIncidences
public import MainNativeBandCalibration
public import DescendantRecurrence

@[expose] public section

/-! Astra 6.2. At a completed parent root, the program's ordinary
observation equals the cardinality of the actual qualified candidates.
The bad-child predicate may inspect the same field. -/
noncomputable section
namespace MainParentActualCandidates
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic MainSelectedBand MainParentChildIncidences
open MainNativeBandCalibration
open scoped Classical BigOperators Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

theorem box {d q y M V Q r : ℕ} [Fact q.Prime] (s : ZMod q) (F : FieldIncidences.Form d)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (root : FieldIncidences.isRoot F q s.val) :
    childBox q y M V Q r s=FieldIncidences.incoming F (carrier y M V Q r) q s.val := by
  ext v
  constructor
  · intro hv
    have pd := FifthChildAlgebra.pointData (q:=q) (y:=y) (M:=M) (V:=V) s hQ hr hv
    have unit := FifthChildAnyModulus.denominatorUnit pd
    have sl := FifthChildAnyModulus.pointSlope pd
    obtain ⟨base,lo,ht,wd,sm,cp,_⟩ := mem_filter.mp hv
    have div := (FieldIncidences.rootAtSlope F v unit).mpr (sl.symm ▸ root)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨base,lo,ht,wd,sm,cp⟩,unit,sl,div⟩
  · intro hv
    exact (inBox (y:=y) (M:=M) (V:=V) (Q:=Q) (r:=r) s F (fun _=>True) v (by simpa using hv)).1

theorem equality {n e p : ℕ} [Fact p.Prime] (N : ℕ) (θ : ℝ) (A : BaseFamily N n)
    (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) (s : ZMod p)
    (xs : List (Option ℤ)) (len : xs.length=n+2) (mark : marked Q r (fieldForm A Q r) s xs) :
    let V:=internalWidth N e
    let S:=carrier (y N) (M N) V Q r
    let F:=tapeForm Q r (fieldForm A Q r) xs
    MainOriginalFibreMoment.hits (e:=e) N θ A .ordinary Q r s (PhysicalFiniteSampler.decode (n+2) xs)=
      ((FieldIncidences.candidates F S (2^next N e θ) p s.val).card:ℝ) := by
  intro V S F
  let P:=childBox p (y N) (M N) V Q r s
  let num:=fun v=>FifthChildPointCase.value p Q r (fieldForm A Q r) v (PhysicalFiniteSampler.decode (n+2) xs)
  let y':=2^next N e θ
  have rt : FieldIncidences.isRoot F p s.val := by
    simpa only [F,onMark (fieldForm A Q r) s xs len mark] using mark.2.2
  have bx : P=FieldIncidences.incoming F S p s.val := box s F hQ hr rt
  have eq : P.filter (fun v=>SmoothIntervals.smooth y' (num v))=FieldIncidences.candidates F S y' p s.val := by
    ext v
    have val (dv : p∣FieldIncidences.norm F v) : num v=FieldIncidences.norm F v/p :=
      Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr dv)
    rw [bx]
    simp only [FieldIncidences.incoming,FieldIncidences.candidates,FieldIncidences.parents,mem_filter]
    constructor
    · rintro ⟨⟨mem,unit,sl,dv⟩,sm⟩
      exact ⟨⟨mem,unit,dv,val dv ▸ sm⟩,sl⟩
    · rintro ⟨⟨mem,unit,dv,sm⟩,sl⟩
      exact ⟨⟨mem,unit,sl,dv⟩,(val dv).symm ▸ sm⟩
  rw [←eq]
  change (∑v∈P,if SmoothIntervals.smooth y' (num v) then (1:ℝ) else 0)=_
  rw [←sum_filter]
  simp

end MainParentActualCandidates
#print axioms MainParentActualCandidates.equality
