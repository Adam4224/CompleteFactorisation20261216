module

public import LateAuxiliaryWeight
public import LateAuxiliaryOuterComparison
public import AuxiliaryDenominatorActual

@[expose] public section

/-! Astra 6.2. Full deterministic denominator-specific references
on the exact late auxiliary field and through every tagged window. -/
noncomputable section
namespace LateAuxiliaryDenominator
open Filter Real Finset IntegerInputScales ActualFieldDegree FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryWeight LateAuxiliaryOuterComparison
open AuxiliaryDenominatorBand (parentsSubset parentRate)
open AuxiliaryTaggedPoints (points)
open OriginalMainCalibration (Mode)
open OriginalUniformSignedScales PhysicalPointTest FixedContentBand
open SignedPhysicalScore (parents rate)
open FifthOwnRationalPopulation (rootScale scaleTop)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

private theorem scaleMask (η : ℝ) (η0 : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀e P h : ℕ, (24/25:ℝ)*H N≤levelY e →
      2^e≤P → 0<h → h≤N → log (h:ℝ)≤η*(P:ℝ) := by
  filter_upwards [geometry,scaleTop.eventually_ge_atTop (4*(1+|log η|)),
    InputDegreeScale.logTop.eventually_ge_atTop 1] with N geo grow big
  intro e P h yl Py h0 hN
  let Y := levelY e
  let a := rootScale N
  let l := lam N
  have pY : exp Y≤(P:ℝ) := by
    change exp (log (((2^e:ℕ):ℝ)))≤_
    rw [exp_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))]
    exact Nat.cast_le.mpr Py
  have l1 : 1≤l := geo.2.1
  have absPos := abs_nonneg (log η)
  have times := mul_le_mul_of_nonneg_right grow (zero_le_one.trans l1)
  change (4*(1+|log η|))*l≤a*l at times
  change (24/25:ℝ)*(a*l)≤Y at yl
  have margin : l≤log η+Y := by
    nlinarith only [times,yl,l1,absPos,
      mul_le_mul_of_nonneg_left l1 absPos,neg_abs_le (log η)]
  have Ln : 0<log (N:ℝ) := zero_lt_one.trans_le big
  have pay : log (N:ℝ)≤η*exp Y := by
    apply (log_le_log_iff Ln (mul_pos η0 (exp_pos _))).mp
    rw [log_mul η0.ne' (exp_pos _).ne',log_exp]
    exact margin
  exact ((log_le_log (Nat.cast_pos.mpr h0) (Nat.cast_le.mpr hN)).trans pay).trans
    (mul_le_mul_of_nonneg_left pY η0.le)

private theorem allowedOne (P : ℕ) : CompleteBandMoment.allowed P 1=CompleteBandMoment.band P := by
  ext p
  simp only [CompleteBandMoment.allowed,mem_filter,and_iff_left_iff_imp]
  intro pm div
  exact (mem_filter.mp pm).2.ne_one (Nat.dvd_one.mp div)

private theorem bandInfo {P p : ℕ} (hp : p∈CompleteBandMoment.band P) : 0<p ∧ P<p ∧ p≤2*P :=
  ⟨(mem_filter.mp hp).2.pos,(mem_Ioc.mp (mem_filter.mp hp).1).1,
    (mem_Ioc.mp (mem_filter.mp hp).1).2⟩

theorem mask (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j)
    (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,∀v : BoxSite j r N,
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      0<q → q≤alphabet mainD 2048 N →
      denominator j r N q v.b o.ask - ref o.ask ⌊edge j r N q v.b⌋₊ v.h ≤
        ε*denominator j r N q v.b o.ask := by
  obtain ⟨P₀,pop⟩ := eventually_atTop.mp ((PhysicalParentBand.population rh grh).and
    (eventually_ge_atTop (2:ℕ)))
  let C := exp (160*8192+1)
  let K := 2*C/ω
  let η := ε/(16*K)
  have kp : 0<K := div_pos (mul_pos (by norm_num) (exp_pos _)) ω0
  have η0 : 0<η := div_pos ep (mul_pos (by norm_num) kp)
  filter_upwards [boundedParent rh late row,LateAuxiliaryWindow.scales late row,AuxiliaryOuterBand.guard P₀,
    scaleMask η η0] with N pair scales ready small
  intro q v o qp qc
  cases o with
  | ordinary =>
    change dens _ _ _ - dens _ _ _ ≤ _
    rw [sub_self]
    exact mul_nonneg ep.le (refNonneg .ordinary _ _)
  | octave P W lo hi wt =>
    let e := exponent j r N
    let A := CompleteBandMoment.allowed P v.h
    let B := (CompleteBandMoment.band P).filter (·∣v.h)
    let J := CompleteBandMoment.band P
    let X := ⌊edge j r N q v.b⌋₊
    let f := fun i=>W i*dens e X i/(i:ℝ)
    have hN := v.high.trans scales.2.2.2.2.2
    obtain ⟨Pp,ph⟩ := ready e P v.h scales.1 lo v.pos hN
    obtain ⟨lc,p2⟩ := pop P Pp
    have lc' := lc v.h v.pos ph
    rw [←CompleteBandMoment.allowedEq] at lc'
    have ηh := small e P v.h scales.1 lo v.pos hN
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
    let anchor := refAt (j:=j) (r:=r) (N:=N) v
    have each (i) (ib : i∈B) (j) (ja : j∈A) : f i≤K*f j := by
      have iJ : i∈J := (mem_filter.mp ib).1
      have jJ : j∈J := (mem_filter.mp ja).1
      obtain ⟨ip,iL,iH⟩ := bandInfo iJ
      obtain ⟨jp,jL,jH⟩ := bandInfo jJ
      have ic := iH.trans (hi.trans scales.2.2.2.2.1)
      have jc := jH.trans (hi.trans scales.2.2.2.2.1)
      have ij : i≤2*j := by omega
      have ji : j≤2*i := by omega
      have comp := pair q j i anchor anchor qp qc jp jc ip ic ji ij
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
          have z : 16*η*K=ε := by dsimp only [η]; field_simp [kp.ne'] <;> ring
          calc
            _ = (16*η*K)*(∑j∈A,f j)*(A.card:ℝ) := by ring
            _ = _ := by rw [z]
    calc
      _ = ∑i∈B,f i := by rw [parts,add_sub_cancel_left]
      _ ≤ ε*(∑i∈A,f i) := deb
      _ ≤ _ := mul_le_mul_of_nonneg_left le ep.le

private theorem weakMask {e : ℕ} (o : Request e) (X h : ℕ) : ref o X h≤ref o X 1 := by
  rw [OriginalMainProxyRadial.expansion,OriginalMainProxyRadial.expansion]
  exact sum_le_sum_of_subset_of_nonneg (parentsSubset o h) (fun p pm _ =>
    mul_nonneg (parentRate o 1 p pm) (div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))

theorem siteSharp (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j)
    (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,∀v : BoxSite j r N,
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      0<q → q≤alphabet mainD 2048 N →
      |ref o.ask (floorRadius q v) v.h - denominator j r N q v.b o.ask|≤
        ε*denominator j r N q v.b o.ask := by
  filter_upwards [sharpParent rh late row,mask rh grh late row ω (ε/2) ω0 (half_pos ep),
    AuxiliaryDenominatorActual.deltaZero.eventually (gt_mem_nhds (by linarith only [ep] : (0:ℝ)<ε/4)),geometry] with N
    sharp maskAt small geo
  intro q v o qp qc
  let X := floorRadius q v
  let E := ⌊edge j r N q v.b⌋₊
  let δ := OriginalScalarScoreTypical.delta N
  have δ0 : 0≤δ := div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (by norm_num)
  have approx : |ref o.ask X v.h-ref o.ask E v.h|≤(2*δ)*ref o.ask E v.h := by
    rw [OriginalMainProxyRadial.expansion,OriginalMainProxyRadial.expansion,
      ←sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro p pm
    obtain ⟨pp,pc⟩ := o.parentBounds pm
    have t := sharp q p v qp qc pp pc
    change |dens (exponent j r N) X p-dens (exponent j r N) E p|≤_ at t
    rw [←mul_sub,abs_mul,abs_of_nonneg (parentRate o.ask v.h p pm)]
    exact (mul_le_mul_of_nonneg_left t (parentRate o.ask v.h p pm)).trans_eq (by ring)
  have w := weakMask o.ask E v.h
  have a := maskAt q v o qp qc
  change ref o.ask E 1-ref o.ask E v.h≤(ε/2)*ref o.ask E 1 at a
  have b := abs_sub_le (ref o.ask X v.h) (ref o.ask E v.h) (ref o.ask E 1)
  change |ref o.ask X v.h-ref o.ask E 1|≤ε*ref o.ask E 1
  rw [abs_of_nonpos (sub_nonpos.mpr w)] at b
  have k := (mul_le_mul_of_nonneg_left w (mul_nonneg (by norm_num) δ0)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [small] : 2*δ≤ε/2) (refNonneg o.ask E 1))
  exact b.trans (by linarith only [approx,a,k])

theorem siteBounded (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,∀v w : BoxSite j r N,
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      0<q → q≤alphabet mainD 2048 N →
      denominator j r N q w.b o.ask≤exp (160*8192+1)*denominator j r N q v.b o.ask := by
  filter_upwards [boundedParent rh late row,LateAuxiliaryWindow.scales late row] with N price scales
  intro q v w o qp qc
  change ref o.ask ⌊edge j r N q w.b⌋₊ 1≤exp (160*8192+1)*ref o.ask ⌊edge j r N q v.b⌋₊ 1
  rw [OriginalMainProxyRadial.expansion,OriginalMainProxyRadial.expansion,mul_sum]
  apply sum_le_sum
  intro p pm
  obtain ⟨pp,pc⟩ := o.parentBounds pm
  have cp := pc.trans scales.2.2.2.2.1
  have k := price q p p (refAt (j:=j) (r:=r) (N:=N) v) (refAt (j:=j) (r:=r) (N:=N) w) qp qc pp cp pp cp (by omega) (by omega)
  rw [edgeSite,edgeSite] at k
  exact (mul_le_mul_of_nonneg_left k (parentRate o.ask 1 p pm)).trans_eq (by ring)


theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p → requests j r N q p →
      ∀ o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),∀s : ZMod q,
      ∀v∈points q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q a s,
      |actualDensity q Q a o.ask v-denominator j r N q v.2 o.ask|≤
        ε*denominator j r N q v.2 o.ask := by
  filter_upwards [siteSharp rh grh late row ω ε ω0 ep,requestCaps late row] with N sharp caps
  intro q p qp pp req o Q Qm a am s v vm
  let u := pointSite (j:=j) (r:=r) pp Qm am s vm
  exact sharp q u o qp (caps q p qp pp req).2.1

theorem bounded (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p → requests j r N q p →
      ∀ o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      let M := fieldHeight j N
      let V := widthAt j r N
      let y := baseCut j N
      ∀Q∈fieldPrimes M,∀a∈offsets M,∀s : ZMod q,∀v∈points q p y M V Q a s,
      ∀Q'∈fieldPrimes M,∀a'∈offsets M,∀s' : ZMod q,∀w∈points q p y M V Q' a' s',
      denominator j r N q w.2 o.ask≤exp (160*8192+1)*denominator j r N q v.2 o.ask := by
  filter_upwards [siteBounded rh late row ω ω0,requestCaps late row] with N compare caps
  intro q p qp pp req o M V y Q Qm a am s v vm Q' Qm' a' am' s' w wm
  let i := pointSite (j:=j) (r:=r) pp Qm am s vm
  let k := pointSite (j:=j) (r:=r) pp Qm' am' s' wm
  exact compare q i k o qp (caps q p qp pp req).2.1


theorem component (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) →
      requests j r N q p → ∀b : ℕ,(widthAt j r N:ℝ)/2≤b → b≤widthAt j r N →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      exp (LateAuxiliarySchedule.reserve j*H N)≤reference j r N q p*denominator j r N q b o.ask := by
  let η := LateAuxiliarySchedule.reserve j/4
  have hp : 0<η := div_pos (LateAuxiliaryRows.reservePos j) (by norm_num)
  have dp := (scalePos late r).2.1
  have m := LateAuxiliaryRows.all late r row
  filter_upwards [LateAuxiliaryWeight.floor rh grh late row 0 ω η (by norm_num) ω0 hp,
    rational rh late row η hp,requestCaps late row,
    (AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_gt_atTop 0,
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N band rational caps Mpos Hpos
  intro q p pp cond req b bL bU o
  have qpos : 0<q := cond.elim (fun e=>e ▸ (by decide)) (fun t=>t.1.pos)
  let M := fieldHeight j N
  let V := widthAt j r N
  have vp : 0<V := Nat.pow_pos (by decide)
  let u : BoxSite j r N := ⟨M*V,b,0,Nat.mul_pos Mpos vp,
    (div_le_self (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg V)) (by norm_num : (1:ℝ)≤8)).trans_eq
      (Nat.cast_mul _ _).symm,le_rfl,bL,bU,le_rfl,zero_le_one⟩
  let l := edge j r N q b
  have uEq : radius q u=l := rfl
  have l0 : 0≤l := by dsimp only [l,edge,outer];positivity
  have low : radius q u/(2*(childAt j r N:ℝ)^(0:ℝ))≤l := by
    rw [uEq,rpow_zero,mul_one]
    exact div_le_self l0 (by norm_num)
  have bb := (band q qpos (caps q p qpos pp req).2.1 u l o low uEq.ge).2
  change _≤ref o.ask ⌊l⌋₊ (M*V) at bb
  have hh : ref o.ask ⌊l⌋₊ (M*V)≤ref o.ask ⌊l⌋₊ 1 := weakMask _ _ _
  have rr := rational q p pp cond req
  have z := mul_le_mul rr (bb.trans hh) (exp_pos _).le ((exp_pos _).le.trans rr)
  rw [←exp_add] at z
  have e : LateAuxiliarySchedule.reserve j*H N≤
      (2*r.width-(r.parent+LateAuxiliaryMargins.sourceTag r)-1/du j/(3*base j)-η)*H N+
        -((ratio j r/3+η)*H N) := by
    rw [←neg_mul,←add_mul]
    apply mul_le_mul_of_nonneg_right _ Hpos.le
    have rs := m.mean
    have rEq : ratio j r/3=(1/du j+du j*r.width)/(3*r.child) := by unfold ratio;ring
    have sEq : LateAuxiliarySchedule.rationalLoss j=1/du j/(3*base j) := by
      unfold LateAuxiliarySchedule.rationalLoss
      rw [div_div]
      ring
    unfold LateAuxiliaryMargins.totalLoss at rs
    rw [←rEq,sEq] at rs
    dsimp only [η]
    linarith only [rs]
  exact (exp_le_exp.mpr e).trans z


end LateAuxiliaryDenominator
#print axioms LateAuxiliaryDenominator.mask
#print axioms LateAuxiliaryDenominator.actual
#print axioms LateAuxiliaryDenominator.bounded


#print axioms LateAuxiliaryDenominator.component
