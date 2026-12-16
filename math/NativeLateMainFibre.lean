module

public import NativeLateMainJointLaw
public import PhysicalLateMainObservation
public import PhysicalRootGuardPrice

@[expose] public section

/-! Astra 6.2. The original complete option word at an admissible late
main root, including the actual setup acceptance probability. -/
noncomputable section
namespace NativeLateMainFibre
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open NativeLateMainSchedule (sigma)
open NativeLateMainIncoming (Incoming incomingData)
open NativeLateMainRootTape (originalSampler sigmaPos)
open OriginalFieldLaw FiniteExpectation PhysicalFiniteSampler OriginalFiniteCoefficientLaw
open FifthIncomingPublic (BaseFamily marked markedMean)
open FifthIncomingNormalization (M)
open OriginalSignedRootTape (finiteMass finiteMean)
open PhysicalAcceptedMoments (accept debit)
open MainPrivateGenusLimit (Rough)
open scoped Classical BigOperators Topology
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option linter.hashCommand false

def original {n q : ℕ} (k N Q r : ℕ) (large : 64≤N.size)
    (f : FieldIncidences.Form (n+2)) (t : ZMod q) : Law (List (Option ℤ)) :=
  conditioned (vectors (sigma k N) N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) (n+2))
    (accepts id (FifthChildRootLaw.event (Q:=Q) (r:=r) f t))

theorem wordOnSupport {n q k N Q r : ℕ} (large : 64≤N.size)
    (f : FieldIncidences.Form (n+2)) (t : ZMod q) (ad : admissible q Q r t)
    (mp : 0<finiteMass N.size (sigma k N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f t))
    {xs : List (Option ℤ)} (hx : xs∈(original k N Q r large f t).support) :
    xs.length=n+2 ∧ marked Q r f t xs := by
  let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f t
  let C := vectors (sigma k N) N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) (n+2)
  let A := accepts id R
  have cp : 0<C.prob A := (PhysicalMarkedGuardMeasure.mass _ _ _ _ R).symm ▸ mp
  change xs∈(conditioned C A).support at hx
  rw [conditioned,dif_pos cp] at hx
  have root : A xs := (mem_filter.mp hx).2
  have len : xs.length=n+2 := by
    rw [root.1]
    simp only [VectorCoefficientLaw.listed,List.length_ofFn]
  exact ⟨len,(FifthIncomingDebit.markSupport f t ad len).mpr root⟩

theorem decoded {n q k N Q r : ℕ} (large : 64≤N.size)
    (f : FieldIncidences.Form (n+2)) (t : ZMod q)
    (mp : 0<finiteMass N.size (sigma k N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f t))
    (G : (Fin (n+2)→ℤ)→ℝ) :
    (original k N Q r large f t).mean (fun xs=>G (decode (n+2) xs))=
      finiteMean N.size (sigma k N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f t) G := by
  let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f t
  let C := vectors (sigma k N) N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) (n+2)
  let A := accepts id R
  let F := fun xs=>G (decode (n+2) xs)
  have m : C.prob A=finiteMass N.size (sigma k N) R := PhysicalMarkedGuardMeasure.mass _ _ _ _ R
  have e := conditionalIntegral C A F
  have keepEq : keep A F=DyadicSearchLaw.completed (R.indicator G) :=
    OriginalMainCountAtPrintedStep.nativeMask R G
  rw [m,keepEq,OriginalFiniteCoefficientLaw.original] at e
  change (conditioned C A).mean F=finiteMean N.size (sigma k N) R G
  unfold finiteMean
  rw [←e]
  exact (mul_div_cancel_left₀ _ mp.ne').symm

theorem unitGuard {k : ℕ} (late : 15≤k) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀(n : ℕ),n+2=mainDegree N →
    ∀q : Incoming k N,∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂)
      (large : 64≤N.size) (Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) → IsUnit (Q:ZMod N) →
    ∀t : ZMod q.val,admissible q.val Q r t →
    let P := original k N Q r large (base.form Q r) t
    q.val.Coprime N ∧
      1-P.prob (accept (N:=N) Q r (base.form Q r))≤exp (-(K*H N)) := by
  filter_upwards [NativeLateMainAccepted.singleIndex late K kp,NativeLateMainRootTape.legalRoot late,FifthOwnSeparated.coefficientPrices] with N cap roots sizes
  intro nz odd rough n dn q B₂ base large Q r hQ hr unit t ad P
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  have d : n+2≤N.size := by
    rw [dn]
    exact (by omega : mainDegree N≤8*mainDegree N).trans sizes.2.1
  obtain ⟨qT,charge⟩ := cap q large
  obtain ⟨q2,_,_,flat,wide,_,qMax⟩ := roots q
  have cop : q.val.Coprime N := (incomingData q).1.coprime_iff_not_dvd.mpr (rough _ (incomingData q).1 qT)
  refine ⟨cop,?_⟩
  let g := FifthChildRootLaw.system (base.form Q r) t q2 ad
  have mEq := (FifthChildRootLaw.systemSize (base.form Q r) t q2 ad).1
  have iEq := (FifthChildRootLaw.systemSize (base.form Q r) t q2 ad).2
  have setEq : g.event=FifthChildRootLaw.event (Q:=Q) (r:=r) (base.form Q r) t :=
    FifthChildRootLaw.systemEvent _ _ _ _
  change 1-(conditioned _ (accepts id (FifthChildRootLaw.event (Q:=Q) (r:=r) (base.form Q r) t))).prob _≤_
  rw [←setEq]
  have a := PhysicalAcceptedMoments.rejection base hQ hr unit odd g
    (by rwa [mEq]) N.size (sigma k N) large (sigmaPos k large) d
    (by rwa [mEq]) (by rw [mEq,dn,mul_add,mul_one];exact wide)
    (by rwa [iEq]) (PhysicalRootGuardPrice.Y N) (pow_pos (by norm_num) _)
    (PhysicalRootGuardPrice.prime_floor rough)
  exact a.trans (by rwa [mEq])

end NativeLateMainFibre
set_option linter.hashCommand false in
#print axioms NativeLateMainFibre.wordOnSupport
set_option linter.hashCommand false in
#print axioms NativeLateMainFibre.decoded
set_option linter.hashCommand false in
#print axioms NativeLateMainFibre.unitGuard
