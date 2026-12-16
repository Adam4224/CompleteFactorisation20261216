module

public import PhysicalPrintedAuxiliaryMoments
public import AuxiliaryAddressTransport
public import DisplayedAuxiliaryGridProbability
public import LateAuxiliaryGridProbability
public import DisplayedAuxiliaryRationalGood
public import LateAuxiliaryRationalGood
public import PhysicalDisplayedAuxiliaryFibreOutcome
import all AuxiliaryPrintedNativeMoments
import all PhysicalLateAuxiliaryJointMoments

@[expose] public section

/-! Astra 6.2. Probability of failure of the actual rational whole-box and cell tests
on each setup. The two counts on each admitted address are centred at their own means. -/
noncomputable section
namespace AuxiliaryAdmittedAddress
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalFieldLaw FiniteExpectation LateAuxiliaryPhysicalLaw
open AuxiliaryPrintedNativeMoments (weight)
open OriginalMainCalibration (Mode)
open FifthOwnRationalPopulation (mesh workScale timeTop)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

def Outcome {N : ℕ} (T : LateAuxiliaryRationalTape.Setup N) (p y V : ℕ) (δ : ℝ) : Prop :=
  let m:=PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
  (1:ℝ)/4≤m ∧ ∀mp : 0<m,
    let J:=PhysicalRootedLaw.rooted (raw T) (mark T) mp
    let A:=fun z : PhysicalRootedLaw.Tape×ZMod T.q=>setup T z.1
    let E:=fun z : PhysicalRootedLaw.Tape×ZMod T.q=>AuxiliaryAddressTransport.failure N p y (mesh N) T.height V z.1.1.1 (z.1.1.2,z.2)
    (1:ℝ)/2≤J.prob A ∧ J.prob E≤24*δ ∧ (conditioned J A).prob E≤48*δ

namespace Displayed
open AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliarySignedScales AuxiliaryDividedAnchors
open SamplingPrimeAcceptedAux (Setup)
open PrintedAuxiliaryPrimeLaw (data)
open NativeAuxiliaryAcceptedCount (avgRationalBound)
open NativeAuxiliaryAcceptedInputs (labelData)

def fee (N : ℕ) := exp (-H N)+(16*exp (-(71/100:ℝ)*H N)+exp (-(70/100:ℝ)*H N))

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(S : Setup N),S.row=R → (S.q=1 ∨ alphabet mainD a N≤S.q) →
    ∀p : ℕ,0<p → p.Coprime S.q → requests S.row N S.q p → S.binary.Monic → Irreducible S.binary → S.binary.natDegree=S.n+2 →
    Outcome (data S) p (alphabet mainD a N) (alphabet d (value S.row.width) N) (fee N) := by
  filter_upwards [DisplayedAuxiliaryGridProbability.actual rh grh row,AuxiliaryActualRationalLaw.actual rh grh row,
    NativeAuxiliaryAcceptedGuards.nonunits rh 1 zero_lt_one,labelData rh grh row 1 zero_lt_one,
    PhysicalPrintedAuxiliaryMoments.fixed rh grh row 1 zero_lt_one 1 zero_lt_one,
    PhysicalPrintedAuxiliaryCount.massBounds rh,PhysicalPrintedAuxiliaryCount.capRough,requestCaps row]
    with N grid population bad labels moments mass top caps
  intro S eq qlim p pp pc req mon irr bd
  subst R
  letI : NeZero N:=⟨S.pos.ne'⟩
  let T:=data S
  let M:=height d N
  let y:=alphabet mainD a N
  let V:=alphabet d (value S.row.width) N
  let o : Mode (parentExp S.row N) (exponent S.row N) 1 zero_lt_one:=.ordinary
  have kind : S.q=1 ∨ S.q.Prime ∧ alphabet mainD a N≤S.q := by
    rcases qlim with eq|low
    · exact Or.inl eq
    · exact S.kind.imp_right (fun t=>⟨t.1,low⟩)
  have ycap : y≤alphabet mainD 2048 N := by
    change alphabet mainD a N ≤ alphabet mainD 2048 N
    unfold alphabet
    apply Nat.pow_le_pow_right (by decide)
    unfold AuxiliaryPrintedScales.bits
    apply Nat.ceil_mono
    have ha : a≤(2048:ℝ) := by norm_num [a,baseLevel,units,OneNorm.Auxiliary.base,OneNorm.Auxiliary.scale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)) constants.2.2.1.le
  have small (l : ℕ) (pr : l.Prime) (h : l≤y) : ¬l∣N := S.rough l pr (h.trans (ycap.trans top))
  have pcap := (caps S.q p S.qp pp req).2.2
  have tagged : N.Coprime p:=(Nat.coprime_of_dvd (fun l pr dv=>S.rough l pr ((Nat.le_of_dvd pp dv).trans (pcap.trans top)))).symm
  let F:=fun Q : ℕ=>if IsUnit (Q:ZMod N) then (0:ℝ) else 1
  have Fb : avg S.q M (fun Q _=>LateAuxiliaryBadField.test N Q)≤exp (-H N) := by
    refine (avgMono (q:=S.q) (M:=M) (g:=fun Q _=>F Q) ?_).trans
      ((avgRationalBound S.env F (fun Q=>by dsimp only [F];split <;> norm_num)).trans ?_)
    · intro Q hQ _ _
      have u : IsUnit (Q:ZMod N) ↔ ¬Q∣N := (ZMod.isUnit_iff_coprime Q N).trans (fieldPrimeData hQ).1.coprime_iff_not_dvd
      by_cases hit : Q∣N <;> simp [F,LateAuxiliaryBadField.test,u,hit]
    · simp only [one_mul] at bad
      apply le_trans _ bad
      apply le_of_eq
      congr 1
      funext Q _r
      by_cases unit:IsUnit (Q:ZMod N) <;> simp [F,unit]
  have chance:=AuxiliaryAddressTransport.prospective N p y (mesh N) M V Fb (population S.q p pp pc kind req).1 (grid S.q p pp pc kind req)
  have mLow:=(mass S).1
  have w:=labels S.n S.q p S.degree pp tagged kind req small S.binary mon irr bd S.base o
  have retained:=moments S rfl qlim p pp pc req irr mon bd o
  have δ0 : 0≤fee N := by unfold fee; positivity
  refine ⟨mLow,?_⟩
  intro mp J A E
  have keep := (retained.2.2 mp).1
  exact ⟨keep,AuxiliaryAddressTransport.transport T _ δ0 chance (fun Q hQ t ht=>(w Q hQ t ht).2.2.1)
    ((by norm_num : (1:ℝ)/8≤1/4).trans mLow) mp keep⟩

end Displayed

namespace Late
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryPrimeMoments
open private admissibleLabel from AuxiliaryPrintedNativeMoments
open private baseLe from PhysicalLateAuxiliaryJointMoments

def fee (j N : ℕ) := exp (-workScale N/4)+(16*exp (-(reserve j/2)*H N)+exp (-(reserve j/4)*H N))

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) : ∀ᶠ N : ℕ in atTop,∀S : Setup j N,S.row=R →
    S.p.Coprime S.q → S.binary.Monic → Irreducible S.binary → S.binary.natDegree=S.n+2 →
    Outcome S.data S.p (baseCut j N) (widthAt j S.row N) (fee j N) := by
  filter_upwards [LateAuxiliaryGridProbability.grid rh grh late row,LateAuxiliaryDeficientFibre.prospective rh grh late row,
    LateAuxiliaryBadField.prospective rh late,LateAuxiliaryPhysicalDeficiency.actual rh grh late row 1 zero_lt_one,
    LateAuxiliaryWeightedProjection.mLower rh late row,LateAuxiliaryRootLaw.finite late,requestCaps late row,
    LateAuxiliaryPrimePrices.actual late 1 zero_lt_one,
    (AuxiliaryRationalReference.alphTop mainD (LateAuxiliarySchedule.base j) (by norm_num [mainD])
      (scalePos late R).1).eventually_gt_atTop 2] with N grid population bad keep mLower law caps room qmin
  intro S eq pc mon irr bd
  subst R
  let T:=S.data
  let m:=reference j S.row N S.q S.p
  have mt : exp (reserve j*H N)≤m:=mLower S.q S.p S.ppos S.kind S.request
  have r0:=population S.q S.p S.ppos pc S.kind S.request
  have rate : exp ((reserve j/2)*H N)/m≤exp (-(reserve j/2)*H N) := by
    have h:=div_le_div_of_nonneg_left (exp_pos ((reserve j/2)*H N)).le (exp_pos (reserve j*H N)) mt
    rwa [←exp_sub,show reserve j/2*H N-reserve j*H N=-(reserve j/2)*H N by ring] at h
  have pop:=r0.trans (mul_le_mul_of_nonneg_left rate (by norm_num : (0:ℝ)≤16))
  have chance:=AuxiliaryAddressTransport.prospective N S.p (baseCut j N) (mesh N) (fieldHeight j N) (widthAt j S.row N)
    (bad S.q) pop (grid S.q S.p S.ppos pc S.kind S.request)
  have δ0 : 0≤fee j N := by unfold fee; positivity
  have top := (room (baseCut j N) (Nat.pow_pos (by decide)) (baseLe late N)).2.2.2.1
  have small (l : ℕ) (pr : l.Prime) (h : l≤baseCut j N) : ¬l∣N := S.rough l pr (h.trans top)
  obtain ⟨_,qY,pY⟩:=caps S.q S.p S.qp S.ppos S.request
  have ptop:=(room S.p S.ppos pY).2.2.2.1
  have tagged : N.Coprime S.p := (Nat.coprime_of_dvd (fun l pr dv=>S.rough l pr ((Nat.le_of_dvd S.ppos dv).trans ptop))).symm
  let o : Mode (parentExp j S.row N) (exponent j S.row N) 1 zero_lt_one:=.ordinary
  have h:=keep S rfl pc tagged small mon irr bd o
  have kind : S.q=1 ∨ S.q.Prime ∧ 2<S.q := S.kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have wc (Q : ℕ) (_hQ : Q∈fieldPrimes T.height) (t : ℕ×ZMod S.q) (ht : t∈labels S.q T.height Q) :
      weight N T.f Q t≤3 :=
    (law S.n S.q Q t.1 S.degree qY kind (T.f Q t.1) t.2 (admissibleLabel (S.kind.imp_right And.left) ht)
      (fun _=>0) (by simp)).2.1
  refine ⟨h.1,?_⟩
  intro mp J A E
  have saved:=(h.2 mp).1
  exact ⟨saved,AuxiliaryAddressTransport.transport T _ δ0 chance wc ((by norm_num : (1:ℝ)/8≤1/4).trans h.1) mp saved⟩

end Late
end AuxiliaryAdmittedAddress
set_option linter.hashCommand false in
#print axioms AuxiliaryAdmittedAddress.Displayed.fixed
set_option linter.hashCommand false in
#print axioms AuxiliaryAdmittedAddress.Late.fixed
