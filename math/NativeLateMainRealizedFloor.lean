module

public import NativeLateMainLowerScalar
public import NativeLateMainFibre
public import PhysicalLateMainCountScales

@[expose] public section

/-! Astra 6.2. Actual scalar and populated-fibre mean floors for the
ordinary late main count, and its setup-conditioned recentering. -/
noncomputable section
namespace NativeLateMainRealizedFloor
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase FifthChildAlgebra
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (fieldHeight timeTop)
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards sigma)
open NativeLateMainIncoming (Incoming incomingData)
open NativeLateMainGeometry (sourceExponent childExponent)
open NativeLateMainDenominator (cap pointRadius density siteClose referenceSite)
open NativeLateMainProjection (points scale densitySum)
open NativeLateMainFibre (original decoded wordOnSupport)
open PhysicalLateMainObservation (observed potential)
open OriginalFieldLaw FiniteExpectation
open OriginalSignedRootTape (finiteMass)
open PhysicalPointTest (test ref)
open OriginalMainCalibration (Mode)
open FifthIncomingPublic (BaseFamily)
open PhysicalAcceptedMoments (accept)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open MainPrivateGenusLimit (Rough)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 21000
set_option linter.hashCommand false
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def siteRef (k N : ℕ) (i : Fin 5) (q Q r : ℕ) (v : ℕ×ℕ) : ℝ :=
  FixedContentBand.dens (childExponent k N i) ⌊pointRadius k N q Q r v⌋₊ 1

theorem range {k N n q Q r : ℕ} [NeZero q] (i : Fin 5) (s : ℕ)
    (f : FieldIncidences.Form (n+2)) (t : ZMod q) (xs : List (Option ℤ)) :
    0≤observed k N i s Q r t f xs ∧
      observed k N i s Q r t f xs≤((points k N i s q Q r t).card:ℝ) := by
  unfold observed
  split
  · unfold potential
    refine ⟨sum_nonneg (fun v _=>(sourcePointUnit (z:=childCeiling k N i) (Q:=Q) (r:=r) f t v xs).1),?_⟩
    have b := sum_le_sum (s:=points k N i s q Q r t)
      (fun v _=>(sourcePointUnit (z:=childCeiling k N i) (Q:=Q) (r:=r) f t v xs).2)
    simpa only [sum_const,nsmul_eq_mul,mul_one] using b
  · exact ⟨le_rfl,Nat.cast_nonneg _⟩

theorem densityFloor {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s : ℕ),Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
    let m := sourceReference q.val (y N) (M N) (sourceWidth k N i) (lowEdge s)
    let b := cap k N i q.val
    let c := scale k N i s q.val
    0<c ∧ c≤2*b*m ∧ ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q.val,
      b/4*((points k N i s q.val Q r t).card:ℝ)≤densitySum k N i s q.val Q r t ∧
      (m/2≤((points k N i s q.val Q r t).card:ℝ) → c/16≤densitySum k N i s q.val Q r t) := by
  filter_upwards [NativeLateMainProjection.scaleBound late rh grh,siteClose late rh,
    NativeLateMainDenominator.weights late rh,actualGuards late,geometry] with N scaleB near weight guard geo
  intro i s hs q qc m b c
  let V := sourceWidth k N i
  let P := lowEdge s
  let D := childDenominators V
  let U := pooledNumerators q.val (y N) (M N) V P
  let g := guard i s hs
  obtain ⟨_m0,b0,c0,_⟩ := scaleB i s hs q qc
  have wb := (weight i s hs q qc).2
  have qp := (incomingData q).1
  have Qφ : (q.val:ℝ)≤2*(q.val.totient:ℝ) := by
    rw [Nat.totient_prime qp,Nat.cast_sub qp.pos,Nat.cast_one]
    have x : (2:ℝ)≤q.val := by exact_mod_cast qp.two_le
    linarith only [x]
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le g.fieldLarge)
  have qp' : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have φp : 0<(q.val.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp.pos)
  have db (v) (hv : v∈D) : density k N i q.val v≤b := by
    apply (div_le_one b0).mp
    exact (le_abs_self _).trans (wb v hv).2
  have sumb := sum_le_sum (s:=D) db
  simp only [sum_const,nsmul_eq_mul] at sumb
  have qcmp : (U.card:ℝ)/(q.val.totient:ℝ)≤(U.card:ℝ)/((q.val:ℝ)/2) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos qp') (by linarith only [Qφ])
  have cL : c≤2*b*m := by
    change scale k N i s q.val≤_
    rw [NativeLateMainProjection.exactScale b0]
    change (∑d∈D,density k N i q.val d)*((U.card:ℝ)/(q.val.totient:ℝ))/(M N:ℝ)≤_
    apply (div_le_div_of_nonneg_right (mul_le_mul sumb qcmp (div_nonneg (Nat.cast_nonneg _) φp.le)
      (mul_nonneg (Nat.cast_nonneg _) b0.le)) mp.le).trans_eq
    change D.card*b*(U.card/((q.val:ℝ)/2))/(M N:ℝ)=2*b*(U.card*D.card/((q.val:ℝ)*(M N:ℝ)))
    field_simp [qp'.ne',mp.ne']
  refine ⟨c0,cL,?_⟩
  intro Q hQ r hr t
  let S := points k N i s q.val Q r t
  let d := density k N i q.val V
  let w := referenceSite g V (div_le_self (Nat.cast_nonneg _) (by norm_num)) le_rfl
  have d0 : 0<d := (near i q.val qp.pos qc w w).1
  have r1 := rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)
  have small : 2*OriginalScalarScoreTypical.delta N≤1/2 := by
    unfold OriginalScalarScoreTypical.delta
    linarith only [r1]
  have allowance := mul_le_mul_of_nonneg_right small d0.le
  have each (v : ℕ×ℕ) (hv : v∈S) : b/4≤siteRef k N i q.val Q r v := by
    have physical := MainRoutedMarked.sourceSubset g.tagAboveSmooth hQ hr t hv
    let u := AuxiliaryEnvelopeAtPoint.site (pointData t hQ hr physical)
    have h := (near i q.val qp.pos qc u w).2
    change |siteRef k N i q.val Q r v-d|≤2*OriginalScalarScoreTypical.delta N*d at h
    change 2*d/4≤_
    linarith only [(abs_le.mp h).1,allowance]
  have z := sum_le_sum (s:=S) each
  simp only [sum_const,nsmul_eq_mul] at z
  have positive : 0≤b/4 := div_nonneg b0.le (by norm_num)
  constructor
  · exact (mul_comm _ _).le.trans z
  · intro enough
    have cL' : c/16≤(b/4)*(m/2) := by linarith only [cL,show b/4*(m/2)=2*b*m/16 by ring]
    exact cL'.trans ((mul_le_mul_of_nonneg_left enough positive).trans ((mul_comm _ _).le.trans z))

theorem originalMean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s n : ℕ),Bands N i s → n+2=mainDegree N →
    (∀p : ℕ,p.Prime → p≤2*lowEdge s → ¬p∣N) → ∀q : Incoming k N,q.val≤childCeiling k N i →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀base : BaseFamily N n (M N) B₂,∀(large : 64≤N.size) (Q r : ℕ),Q∈fieldPrimes (M N) →
      r∈offsets (M N) → IsUnit (Q:ZMod N) → ∀t : ZMod q.val,admissible q.val Q r t →
    let f := base.form Q r
    let P := original k N Q r large f t
    let Z := observed k N i s Q r t f
    let count := ((points k N i s q.val Q r t).card:ℝ)
    let m := sourceReference q.val (y N) (M N) (sourceWidth k N i) (lowEdge s)
    (∀v∈points k N i s q.val Q r t,
      exp (-H N)≤siteRef k N i q.val Q r v ∧
      lowerConstant*siteRef k N i q.val Q r v≤
        P.mean (sourcePointTest q.val (childCeiling k N i) Q r f t v)) ∧
    lowerConstant*densitySum k N i s q.val Q r t≤P.mean Z ∧
    lowerConstant*exp (-H N)*count≤P.mean Z ∧
    (m/2≤count → lowerConstant*(scale k N i s q.val/16)≤P.mean Z) := by
  have low := (eventually_all_finset (univ : Finset (Fin 5))).mpr (fun i _=>
    NativeLateMainLowerScalar.actual rh grh late i 1 zero_lt_one)
  filter_upwards [low,NativeLateMainRootTape.finite late,actualGuards late,densityFloor late rh grh,
    timeTop.eventually_ge_atTop 0] with N scalar rooted guard den H0
  intro i s n hs deg rough q cut B₂ irr mon d base large Q r hQ hr qu t ht f P Z count m
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let S := points k N i s q.val Q r t
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f t
  let mode : Mode (sourceExponent k N i) (childExponent k N i) 1 zero_lt_one := .ordinary
  have mp : 0<finiteMass N.size (sigma k N) E :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr (incomingData q).1.pos))).trans_le
      (rooted n deg q large Q r f t ht (fun _=>0) (by simp)).1
  have each (v : ℕ×ℕ) (hv : v∈S) :
      exp (-H N)≤siteRef k N i q.val Q r v ∧ lowerConstant*siteRef k N i q.val Q r v≤
        P.mean (sourcePointTest q.val (childCeiling k N i) Q r f t v) := by
    have yd := (guard i s hs).tagAboveSmooth
    have vdata : PointData q.val (2*lowEdge s) (M N) (sourceWidth k N i) Q r t v :=
      pointData t hQ hr (MainRoutedMarked.sourceSubset yd hQ hr t hv)
    let G := fun x=>(test mode.ask).read (FifthChildPointCase.value q.val Q r f v x)
    have lower := scalar i (mem_univ _) n q.val (2*lowEdge s) Q r deg
      (Or.inr ⟨q,rfl⟩) cut rough hQ hr B₂ mon irr d base mode t (Or.inr ht) v vdata
    have dL := (exp_le_exp.mpr (by linarith only [H0] : -H N≤ -(966/1000:ℝ)*H N)).trans lower.1
    have same : P.mean (sourcePointTest q.val (childCeiling k N i) Q r f t v)=P.mean (fun xs=>G (PhysicalFiniteSampler.decode (n+2) xs)) := by
      apply P.congr
      intro xs xsP
      obtain ⟨l,mark⟩ := wordOnSupport large f t ht mp xsP
      exact PhysicalLateMainObservation.onSite i f t xs l mark yd hQ hr v hv
    rw [same,decoded large f t mp G]
    simpa only [siteRef,G,f,mode,Mode.ask,ref,PhysicalLateMainLaw.finite,if_neg (incomingData q).1.ne_one] using And.intro dL lower.2
  have sum : lowerConstant*densitySum k N i s q.val Q r t≤P.mean Z := by
    change lowerConstant*(∑v∈S,siteRef k N i q.val Q r v)≤P.mean Z
    rw [mul_sum]
    have z := sum_le_sum (s:=S) (fun v hv=>(each v hv).2)
    have sums : P.mean Z=∑v∈S,P.mean (sourcePointTest q.val (childCeiling k N i) Q r f t v) := by
      change P.mean (observed k N i s Q r t f)=_
      unfold observed
      simp only [qu,if_true,potential]
      exact P.mean_sum _ _
    exact z.trans_eq sums.symm
  have countBound : lowerConstant*exp (-H N)*count≤lowerConstant*densitySum k N i s q.val Q r t := by
    have z := sum_le_sum (s:=S) (fun v hv=>(each v hv).1)
    simp only [sum_const,nsmul_eq_mul] at z
    exact (by ring :
      lowerConstant*exp (-H N)*count=lowerConstant*(count*exp (-H N))).le.trans
      (mul_le_mul_of_nonneg_left z lowerConstant_pos.le)
  refine ⟨each,sum,countBound.trans sum,?_⟩
  intro sufficient
  exact (mul_le_mul_of_nonneg_left (((den i s hs q cut).2.2 Q hQ r hr t).2 sufficient) lowerConstant_pos.le).trans sum

end NativeLateMainRealizedFloor
set_option linter.hashCommand false in
#print axioms NativeLateMainRealizedFloor.densityFloor
set_option linter.hashCommand false in
#print axioms NativeLateMainRealizedFloor.originalMean
