module

public import NativeMainIncomingDenominator
public import Batteries.Tactic.OpenPrivate
public import AuxiliaryDenominatorActual
import all AuxiliaryDenominatorBand

@[expose] public section

/-! Astra 6.2. The deterministic denominator reference on the displayed
main internal boxes, including the full public parent band. -/
noncomputable section
namespace PrintedMainDenominatorReference

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration
open OriginalUniformSignedScales PhysicalPointTest FixedContentBand
open AuxiliaryOuterReferences (Site)
open FifthOwnRationalPopulation (rootScale workScale scaleTop)
open AuxiliaryDenominatorBand (parentRate parentsSubset)
open NativeMainIncomingDenominator (edge refSite)
open scoped Classical BigOperators Topology
open private scaleMask allowedOne bandInfo from AuxiliaryDenominatorBand
set_option maxHeartbeats 6500000
set_option maxRecDepth 19000

def weight (N e q : ℕ) (θ : ℝ) (o : Request (next N e θ)) (b : ℕ) : ℝ :=
  ref o ⌊edge N e q b⌋₊ 1

theorem weakMask {e : ℕ} (o : Request e) (X h : ℕ) : ref o X h≤ref o X 1 := by
  rw [OriginalMainProxyRadial.expansion,OriginalMainProxyRadial.expansion]
  exact sum_le_sum_of_subset_of_nonneg (parentsSubset o h) (fun p pm _ =>
    mul_nonneg (parentRate o 1 p pm)
      (div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))

theorem parentCompare (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(e q p t : ℕ) (θ : ℝ) (v : Site (M N) (internalWidth N e)),
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
      0<q → q≤2^e → 0<p → p≤2^e → 0<t → t≤2^e → p≤2*t → t≤2*p →
      let X := ⌊edge N e q v.b⌋₊
      dens (next N e θ) X t≤exp 161*dens (next N e θ) X p := by
  filter_upwards [dividedAnchors rh 0 (by norm_num),cutBounds,
    PhysicalOuterComparison.compare rh 1 (by norm_num),scaleTop.eventually_ge_atTop 1] with N anchors cuts cmp a1
  intro e q p t θ v elo ehi θp θhi cut qp qhi pp pc tp tc pt tt X
  let s:=refSite v
  let Y:=next N e θ
  have ra (k : ℕ) (kp : 0<k) (kc : k≤2^e) :=
    anchors e q s.h s.b k θ s.t (edge N e q v.b) elo ehi θp θhi cut
      qp qhi s.pos s.high s.left s.right s.t0 s.t1 kp kc
      (by rw [rpow_zero,mul_one];exact div_le_self (by unfold ShortScorePhysicalWidth.outer;positivity) (by norm_num))
      le_rfl
  have aa := ra p pp pc
  have bb := ra t tp tc
  have pX : p≤X := aa.2.1
  have tX : t≤X := bb.2.1
  have Xa : (0:ℝ)<X := Nat.cast_pos.mpr (pp.trans_le pX)
  have pa : (0:ℝ)<p := Nat.cast_pos.mpr pp
  have ta : (0:ℝ)<t := Nat.cast_pos.mpr tp
  have tt' : (t:ℝ)≤2*p := by exact_mod_cast tt
  have pt' : (p:ℝ)≤2*t := by exact_mod_cast pt
  have span : |log (((X:ℝ)/p)/((X:ℝ)/t))|≤rootScale N := by
    rw [show ((X:ℝ)/p)/((X:ℝ)/t)=(t:ℝ)/p by
      field_simp [Xa.ne',pa.ne',ta.ne']]
    apply (abs_le.mpr ?_ : |log ((t:ℝ)/p)|≤log 2).trans
      ((log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by linarith only [a1]))
    constructor
    · rw [show log ((t:ℝ)/p)=-log ((p:ℝ)/t) by rw [←log_inv,inv_div]]
      exact neg_le_neg (log_le_log (div_pos pa ta) ((div_le_iff₀ ta).mpr pt'))
    · exact log_le_log (div_pos ta pa) ((div_le_iff₀ pa).mpr tt')
  have r := cuts e θ θp cut ehi
  have ax : index Y X p≤3*rootScale N := by
    exact aa.2.2.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans a1))
  exact (cmp Y X X p t pp pX tp tX aa.2.2.1 ax r.1 r.2.1
    (by simpa only [one_mul] using span)).trans_eq (by norm_num [Y])

theorem mask (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(e q : ℕ) (θ : ℝ) (v : Site (M N) (internalWidth N e)),
      ∀o : Mode e (next N e θ) ω ω0,
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
      0<q → q≤2^e → v.h≤N →
      weight N e q θ o.ask v.b-ref o.ask ⌊edge N e q v.b⌋₊ v.h≤ε*weight N e q θ o.ask v.b := by
  obtain ⟨P₀,pop⟩ := eventually_atTop.mp ((PhysicalParentBand.population rh grh).and
    (eventually_ge_atTop (2:ℕ)))
  let C := exp 161
  let K := 2*C/ω
  let η := ε/(16*K)
  have kp : 0<K := div_pos (mul_pos (by norm_num) (exp_pos _)) ω0
  have η0 : 0<η := div_pos ep (mul_pos (by norm_num) kp)
  filter_upwards [parentCompare rh,cutBounds,AuxiliaryOuterBand.guard P₀,
    scaleMask η η0] with N pair cuts ready small
  intro e₀ q θ v o elo ehi θp θhi step qp qc hN
  have lower := (cuts e₀ θ θp step ehi).1
  cases o with
  | ordinary =>
    change dens _ _ _ - dens _ _ _ ≤ _
    rw [sub_self]
    exact mul_nonneg ep.le (refNonneg .ordinary _ _)
  | octave P W lo hi wt =>
    let e := next N e₀ θ
    let A := CompleteBandMoment.allowed P v.h
    let B := (CompleteBandMoment.band P).filter (·∣v.h)
    let J := CompleteBandMoment.band P
    let X := ⌊edge N e₀ q v.b⌋₊
    let f := fun i=>W i*dens e X i/(i:ℝ)
    obtain ⟨Pp,ph⟩ := ready e P v.h lower lo v.pos hN
    obtain ⟨lc,p2⟩ := pop P Pp
    have lc' := lc v.h v.pos ph
    rw [←CompleteBandMoment.allowedEq] at lc'
    have ηh := small e P v.h lower lo v.pos hN
    have pp : (0:ℝ)<P := Nat.cast_pos.mpr (by omega)
    have lp : 0<log (P:ℝ) := log_pos (Nat.one_lt_cast.mpr (by omega))
    have l2 : log (2*P:ℕ)≤2*log (P:ℝ) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) pp.ne']
      linarith only [log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤P by exact_mod_cast p2)]
    have lg : 0<log (2*P:ℕ) := log_pos (by exact_mod_cast (show 1<2*P by omega))
    have Ag : 0<(A.card:ℝ) := (div_pos pp (mul_pos (by norm_num) lg)).trans_le lc'
    have logB : (B.card:ℝ)*log (P:ℝ)≤PrivateSplitSupply.logMass B := by
      calc
        _ = ∑_p∈B,log (P:ℝ) := by simp
        _ ≤ _ := sum_le_sum (fun i hi=>log_le_log pp (Nat.cast_le.mpr (bandInfo (mem_filter.mp hi).1).2.1.le))
    have logH := PrivateSplitSupply.ramified v.pos J (fun i im => (mem_filter.mp im).2)
    have cardA := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) lg)).mp lc'
    have Ppay : (P:ℝ)≤16*(A.card:ℝ)*log (P:ℝ) := by
      nlinarith only [cardA,mul_le_mul_of_nonneg_left l2 Ag.le]
    have Bpay : (B.card:ℝ)≤(16*η)*(A.card:ℝ) := by
      apply (mul_le_mul_iff_left₀ lp).mp
      nlinarith only [logB,logH,ηh,mul_le_mul_of_nonneg_left Ppay η0.le]
    have dens0 (p : ℕ) : 0≤dens e X p :=
      div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have f0 (i) (im : i∈J) : 0≤f i := by
      dsimp only [f]
      exact div_nonneg (mul_nonneg (ω0.le.trans (wt i im).1) (dens0 i)) (Nat.cast_nonneg _)
    have each (i) (ib : i∈B) (j) (ja : j∈A) : f i≤K*f j := by
      have iJ : i∈J := (mem_filter.mp ib).1
      have jJ : j∈J := (mem_filter.mp ja).1
      obtain ⟨ip,iL,iH⟩ := bandInfo iJ
      obtain ⟨jp,jL,jH⟩ := bandInfo jJ
      have ic := iH.trans hi
      have jc := jH.trans hi
      have ij : i≤2*j := by omega
      have ji : j≤2*i := by omega
      have comp := pair e₀ q j i θ v elo ehi θp θhi step qp qc jp jc ip ic ji ij
      change dens e X i≤C*dens e X j at comp
      exact AuxiliaryOuterBand.weightPrice ω0 (exp_pos _).le (dens0 j)
        (dens0 i) (Nat.cast_pos.mpr ip) (Nat.cast_pos.mpr jp)
        (by exact_mod_cast ji) (wt i iJ).2 (wt j jJ).1 comp rfl rfl
    have parts : (∑i∈J,f i)=(∑i∈A,f i)+(∑i∈B,f i) := by
      rw [show J=A∪B by
        ext i
        simp only [A,B,J,CompleteBandMoment.allowed,mem_filter,mem_union]
        by_cases z : i∣v.h <;> simp [z],sum_union]
      exact disjoint_left.mpr (fun i ia ib=>(mem_filter.mp ia).2 (mem_filter.mp ib).2)
    have sumA : 0≤∑i∈A,f i := sum_nonneg (fun i im=>f0 i (mem_filter.mp im).1)
    change ref (.band P ω W lo ω0 wt) X 1-ref (.band P ω W lo ω0 wt) X v.h≤
      ε*ref (.band P ω W lo ω0 wt) X 1
    simp only [ref,allowedOne,ScalarContentBounds.reference]
    change (∑i∈J,f i)-(∑i∈A,f i)≤ε*(∑i∈J,f i)
    have le : (∑i∈A,f i)≤∑i∈J,f i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset (fun i=>¬i∣v.h) J) (fun i hi _=>f0 i hi)
    have deb : (∑i∈B,f i)≤ε*(∑i∈A,f i) := by
      apply (mul_le_mul_iff_left₀ Ag).mp
      calc
        _ = ∑i∈B,∑_j∈A,f i := by
          rw [sum_mul]
          apply sum_congr rfl
          intro i _
          simp [mul_comm]
        _ ≤ ∑_i∈B,∑j∈A,K*f j := sum_le_sum (fun i im=>sum_le_sum (fun j jm=>each i im j jm))
        _ = (B.card:ℝ)*(K*(∑j∈A,f j)) := by simp [mul_sum]
        _ ≤ ((16*η)*(A.card:ℝ))*(K*(∑j∈A,f j)) :=
          mul_le_mul_of_nonneg_right Bpay (mul_nonneg kp.le sumA)
        _ = _ := by
          have z : 16*η*K=ε := by dsimp only [η]; field_simp [kp.ne']
          calc
            _ = (16*η*K)*(∑j∈A,f j)*(A.card:ℝ) := by ring
            _ = _ := by rw [z]
    calc
      _ = ∑i∈B,f i := by rw [parts,add_sub_cancel_left]
      _ ≤ ε*(∑i∈A,f i) := deb
      _ ≤ _ := mul_le_mul_of_nonneg_left le ep.le

theorem siteSharp (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(e q : ℕ) (θ : ℝ) (v : Site (M N) (internalWidth N e)),
      ∀o : Mode e (next N e θ) ω ω0,
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
      0<q → q≤2^e → v.h≤N →
      |ref o.ask (MainOuterReferences.radius N q v) v.h-weight N e q θ o.ask v.b|≤
        ε*weight N e q θ o.ask v.b := by
  filter_upwards [NativeMainIncomingDenominator.sharpParent rh,mask rh grh ω (ε/2) ω0 (half_pos ep),
    AuxiliaryDenominatorActual.deltaZero.eventually (gt_mem_nhds (by linarith only [ep] : (0:ℝ)<ε/4)),geometry]
    with N sharp maskAt small geo
  intro e q θ v o elo ehi θp θhi step qp qc hN
  let X := MainOuterReferences.radius N q v
  let E := ⌊edge N e q v.b⌋₊
  let δ := OriginalScalarScoreTypical.delta N
  have δ0 : 0≤δ := div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (by norm_num)
  have approx : |ref o.ask X v.h-ref o.ask E v.h|≤(2*δ)*ref o.ask E v.h := by
    rw [OriginalMainProxyRadial.expansion,OriginalMainProxyRadial.expansion,←sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro p pm
    obtain ⟨pp,pc⟩ := o.parentBounds pm
    have t := sharp e q p θ v elo ehi θp θhi step qp qc pp pc
    change |dens (next N e θ) X p-dens (next N e θ) E p|≤_ at t
    rw [←mul_sub,abs_mul,abs_of_nonneg (parentRate o.ask v.h p pm)]
    exact (mul_le_mul_of_nonneg_left t (parentRate o.ask v.h p pm)).trans_eq (by ring)
  have w := weakMask o.ask E v.h
  have a := maskAt e q θ v o elo ehi θp θhi step qp qc hN
  change ref o.ask E 1-ref o.ask E v.h≤(ε/2)*ref o.ask E 1 at a
  have b := abs_sub_le (ref o.ask X v.h) (ref o.ask E v.h) (ref o.ask E 1)
  change |ref o.ask X v.h-ref o.ask E 1|≤ε*ref o.ask E 1
  rw [abs_of_nonpos (sub_nonpos.mpr w)] at b
  have k := (mul_le_mul_of_nonneg_left w (mul_nonneg (by norm_num) δ0)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [small] : 2*δ≤ε/2) (refNonneg o.ask E 1))
  exact b.trans (by linarith only [approx,a,k])

end PrintedMainDenominatorReference
#print axioms PrintedMainDenominatorReference.parentCompare
#print axioms PrintedMainDenominatorReference.mask
#print axioms PrintedMainDenominatorReference.siteSharp
