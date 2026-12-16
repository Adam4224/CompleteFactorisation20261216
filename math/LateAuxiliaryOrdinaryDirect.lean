module

public import LateAuxiliaryDirectPrice
public import LateAuxiliaryExecutionCounts

@[expose] public section

/-! Astra 6.2. The direct failure charge on the same marked and
unmarked scalar tape used in the actual backward search. -/
noncomputable section
namespace LateAuxiliaryOrdinaryDirect
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryPhysicalLaw (raw mark)
open LateAuxiliaryExecutionCounts (phase nativeMean ordinaryCount)
open LateAuxiliaryPhysicalQuota (mean ordinary)
open LateAuxiliaryPrimeMoments (Setup)
open LateAuxiliaryDirectPrice (coefficient fail)
open AuxiliaryExecutedFrame (Mode)
open MainParentChildIncidences (tapeForm)
open FifthOwnRationalPopulation (mesh)
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 23000

def test {j N n q : ℕ} (R : Row) (p Q r : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (jp : 0<N.size) (xs : List (Option ℤ)) : Prop :=
  AuxiliaryAddressTransport.failure N p (baseCut j N) (mesh N) (fieldHeight j N) (widthAt j R N) Q (r,s) ∨
    FiniteRealizedTail.failure (1/2) (mean (j:=j) (r:=R) p Q r s f jp)
      (LateAuxiliaryRealizedFloor.hitsOnWord p Q r s f (ordinary j N R).ask xs)

theorem notTest {j N n Q r : ℕ} (R : Row) (m : Mode)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (jp : 0<N.size)
    (valid : m.valid (baseCut j N)) (len : xs.length=n+2)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (root : m.parent=1 ∨ marked Q r f (phase m) xs)
    (pass : ¬test (j:=j) R m.tag Q r (phase m) f jp xs) :
    let P:=m.rationalSet (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r
    let Z:=m.ordinarySet (tapeForm Q r f xs) (childAt j R N) (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r
    let μ:=nativeMean j N Q r R m f jp
    ¬Q∣N ∧ reference j R N m.parent m.tag/2≤(P.card:ℝ) ∧
      μ/2≤(Z.card:ℝ) ∧ (Z.card:ℝ)≤3*μ/2 := by
  intro P Z μ
  have alive : ¬Q∣N := fun h=>pass (Or.inl (Or.inl h))
  have grid : AuxiliaryRationalAddress.good m.tag (baseCut j N) (mesh N) (fieldHeight j N)
      (widthAt j R N) Q (r,phase m) := not_not.mp (fun h=>pass (Or.inl (Or.inr h)))
  have equiv : P=AuxiliaryTaggedPoints.points m.parent m.tag (baseCut j N) (fieldHeight j N)
      (widthAt j R N) Q r (phase m) := by cases m <;> rfl
  have enough : reference j R N m.parent m.tag/2≤(P.card:ℝ) := by rw [equiv]; exact grid.1
  have h := ordinaryCount R m f xs valid len done root alive
  have ordinary : |(Z.card:ℝ)-μ|≤μ/2 := by
    rw [h]
    have x : ¬(1/2)*μ < |LateAuxiliaryRealizedFloor.hitsOnWord m.tag Q r (phase m) f (LateAuxiliaryPhysicalQuota.ordinary j N R).ask xs-μ| :=
      fun z=>pass (Or.inr (Or.inr z))
    exact (le_of_not_gt x).trans_eq (by ring)
  obtain ⟨l,u⟩:=abs_le.mp ordinary
  exact ⟨alive,enough,by linarith only [l],by linarith only [u]⟩

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=fieldDegree j N →
      0<p → p.Coprime q → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j R N q p →
      0<N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀(F : Polynomial (ZMod 2)),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) F) (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N)),
    let M:=fieldHeight j N
    let u:=AuxiliaryActualRootLaw.sampler N large
    let jp : 0<N.size := (by decide : 0<64).trans_le large
    let e:=coefficient*(D N)^(-7*B N)
    (q.Prime → markedMean u M base.form (fun Q r (s : ZMod q) xs=>
      if test (j:=j) R p Q r s (base.form Q r) jp xs then 1 else 0)≤e) ∧
    (q=1 → AuxiliaryCleanTape.tapeMean u M (n+2) (fun Q r xs=>
      if test (j:=j) R p Q r (0:ZMod 1) (base.form Q r) jp xs then 1 else 0)≤e) := by
  filter_upwards [LateAuxiliaryDirectPrice.actual rh grh late row] with N result
  intro n q p inst deg pp pc kind req pos odd rough F mon irr bd base large env M u jp e
  let S : Setup j N:=⟨pos,odd,rough,n,deg,F,base,R,row,q,kind,p,pp,req,env⟩
  have rawBound := result S rfl pc mon irr bd
  constructor
  · intro pr
    let A := fun Q r (s : ZMod q) xs=>if test (j:=j) R p Q r s (base.form Q r) jp xs then (1:ℝ) else 0
    have eq : PhysicalRootedLaw.count (raw S.data) (mark S.data) (fun z=>A z.1.1.1 z.1.1.2 z.2 z.1.2)=
        markedMean u M base.form A := LateAuxiliaryPhysicalCountFit.markedNumerator S.data pr large A
    rw [←eq]; exact rawBound
  · intro q1
    subst q
    let G := fun Q r xs=>if test (j:=j) R p Q r (0:ZMod 1) (base.form Q r) jp xs then (1:ℝ) else 0
    have cmp : PhysicalRootedLaw.count (LateAuxiliaryPhysicalLaw.raw S.data) (mark S.data)
       (fun z=>if fail S z then (1:ℝ) else 0)=
      PhysicalRootedLaw.count (LateAuxiliaryPhysicalLaw.raw S.data) (mark S.data)
        (fun z=>G z.1.1.1 z.1.1.2 z.1.2) := by
      unfold PhysicalRootedLaw.count
      apply FiniteExpectation.Law.congr
      intro z _
      apply sum_congr rfl
      intro s _
      have q1 : S.data.q=1 := rfl
      letI : Subsingleton (ZMod S.data.q) := q1.symm ▸ (inferInstanceAs (Subsingleton (ZMod 1)))
      have eq : s=(0:ZMod S.data.q) := Subsingleton.elim _ _
      subst s
      rfl
    rw [cmp,LateAuxiliaryPhysicalCountFit.ownNumerator S.data rfl G] at rawBound
    exact rawBound

end LateAuxiliaryOrdinaryDirect
set_option linter.hashCommand false in
#print axioms LateAuxiliaryOrdinaryDirect.original
