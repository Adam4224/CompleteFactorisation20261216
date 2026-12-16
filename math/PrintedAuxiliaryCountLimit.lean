module

public import PrintedAuxiliaryEnvelopePrice
public import PrintedAuxiliarySiteCentre
public import AuxiliaryProxyConcentration
public import PhysicalAuxiliaryObservedMix
public import PhysicalLateCountArithmetic
public import PhysicalLateAuxiliaryJointProxy
public import PhysicalLateAuxiliaryErrors

@[expose] public section

/-! Astra 6.2. Square error of the complete displayed auxiliary count on
the original weighted rational and finite coefficient law, including exhaustion. -/
noncomputable section
namespace PrintedAuxiliaryCountLimit
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalMainCalibration (Mode)
open PhysicalPointTest PrintedAuxiliaryDenominatorReference
open PrintedAuxiliarySiteCentre (siteSum gapSq rationalError)
open PrintedAuxiliaryWeightedProjection (bias biasCap)
open AuxiliaryCompletedLaw (expectation observed)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySquareExpansion (mass)
open OriginalMainProxyConcentration (error)
open FifthOwnRationalPopulation (timeTop workTop workScale)
open scoped Classical Topology BigOperators
set_option maxRecDepth 22500
set_option maxHeartbeats 11000000

def value {n q : ℕ} (N : ℕ) (R : Row) (p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (o : Request (exponent R N)) (Q a : ℕ) (s : ZMod q) :=
  observed (AuxiliaryPrintedNativeMoments.hits R N p f o Q a s)

def proxy {n q : ℕ} (N : ℕ) (R : Row) (p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (o : Request (exponent R N)) (Q a : ℕ) (s : ZMod q) :=
  fun xs : Option (Fin (n+2)→ℤ)=>∑v∈PrintedAuxiliarySiteCentre.points R (N:=N) q p Q a s,
    observed (fun z=>AuxiliaryPrintedNativeMoments.proxy N (FifthSourceUnit.step Q a v).natAbs o
      (AuxiliaryPointDensity.radius d N q Q a v) (FifthChildPointCase.value q Q a (f Q a) v z)) xs

def residual {n q : ℕ} (N : ℕ) (R : Row) (p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (o : Request (exponent R N)) (Q a : ℕ) (s : ZMod q) :=
  observed (fun z=>∑v∈PrintedAuxiliarySiteCentre.points R (N:=N) q p Q a s,
    AuxiliaryOriginalPair.residual N (FifthSourceUnit.step Q a v).natAbs o
      (AuxiliaryPointDensity.radius d N q Q a v) (FifthChildPointCase.value q Q a (f Q a) v z))

theorem decomposition {n q : ℕ} (N : ℕ) (R : Row) (p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (o : Request (exponent R N)) (Q a : ℕ) (s : ZMod q) (xs : Option (Fin (n+2)→ℤ)) :
    value N R p f o Q a s xs=proxy N R p f o Q a s xs+residual N R p f o Q a s xs := by
  cases xs with
  | none => simp [value,proxy,residual,observed]
  | some xs =>
    simp only [value,proxy,residual,observed,AuxiliaryPrintedNativeMoments.hits,Option.elim_some]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro _ _
    unfold AuxiliaryPrintedNativeMoments.proxy
    ring

theorem unnormalized (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p →
    N.Coprime p → p.Coprime q → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (height d N) B₂) (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let m := weightedReference R N q p o.ask
    let W := AuxiliaryPrintedNativeMoments.weight (q:=q) N base.form
    let Z := value N R p base.form o.ask
    0<m ∧ avg q M (fun Q t=>W Q t*expectation (Q:=Q) (r:=t.1) N (base.form Q t.1) t.2
      (fun x=>(Z Q t.1 t.2 x/m-bias M Q)^2))≤ε := by
  let η := min (1:ℝ) (sqrt (ε/2400))
  have ηp : 0<η := lt_min zero_lt_one (sqrt_pos.mpr (div_pos ep (by norm_num)))
  have η1 : η≤1 := min_le_left _ _
  have ηDeb : 16*η^2≤ε/150 := by
    have h := pow_le_pow_left₀ ηp.le (min_le_right (1:ℝ) (sqrt (ε/2400))) 2
    rw [sq_sqrt (div_nonneg ep.le (by norm_num))] at h
    linarith only [h]
  have rh0 : Tendsto rationalError atTop (𝓝 0) := by
    unfold rationalError
    have H0 : Tendsto (fun N=>exp (-(7/10:ℝ)*H N)) atTop (𝓝 0) := by
      apply tendsto_exp_atBot.comp
      have t := (tendsto_const_mul_atTop_of_pos (show (0:ℝ)<7/10 by norm_num)).2 timeTop
      simpa only [neg_mul] using! tendsto_neg_atTop_atBot.comp t
    have W0 : Tendsto (fun N=>exp (-workScale N/16)) atTop (𝓝 0) := by
      apply tendsto_exp_atBot.comp
      simpa only [neg_div] using! tendsto_neg_atTop_atBot.comp
        ((tendsto_div_const_atTop_of_pos (show (0:ℝ)<16 by norm_num)).2 workTop)
    simpa only [mul_zero,add_zero] using (H0.const_mul 2).add (W0.const_mul 8)
  obtain ⟨zErr,zSigned0,_⟩:=PhysicalLateAuxiliaryErrors.decay 12
  have zSigned : Tendsto (fun N=>2*PrintedAuxiliaryEnvelopePrice.factor^2*(D N)^(-7*B N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using zSigned0.const_mul (2*PrintedAuxiliaryEnvelopePrice.factor^2)
  let ht := AuxiliaryFieldGeometry.heightTop d constants.1
  filter_upwards [PrintedAuxiliarySiteCentre.prospective rh grh row ω ω0 η ηp,
    AuxiliaryProxyConcentration.field rh grh row ω ω0,AuxiliaryLocalCount.original rh grh row ω ω0,
    PrintedAuxiliaryEnvelopePrice.reference rh grh row ω ω0,component rh grh row ω ω0,
    AuxiliaryFiniteTransfer.original row,requestCaps row,
    ht.eventually_ge_atTop 32,ht.eventually AuxiliaryFieldGeometry.priceSmall,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    rh0.eventually (gt_mem_nhds (show 0<min (1:ℝ) (ε/2400) by positivity)),
    zErr.eventually (gt_mem_nhds (show 0<min (1/100:ℝ) (ε/10000) by positivity)),
    zSigned.eventually (gt_mem_nhds (show 0<ε/12 by positivity)),geometry] with
      N centres proxyLaw residualLaw envelope positive tape caps M32 Mprice jp qLarge rare err sig geo
  intro n q p ins deg pp np pc kind req rough B₂ mon irr bd base o M m W Z
  have m0 : 0<m := (exp_pos _).trans_le (positive q p pp kind req o)
  let q0 := NeZero.pos q
  have env : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (FifthOwnRationalPopulation.envLower rh M32 Mprice)
  let f := base.form
  let S := fun Q (t : ℕ×ZMod q)=>siteSum R q p Q t.1 t.2 o.ask
  let T := fun Q (t : ℕ×ZMod q)=>residual N R p f o.ask Q t.1 t.2
  let U := fun Q (t : ℕ×ZMod q)=>proxy N R p f o.ask Q t.1 t.2
  let E := fun Q (t : ℕ×ZMod q)=>(gapSq R q p Q t.1 t.2 o.ask)
  let QL := fun Q (t : ℕ×ZMod q)=>expectation (Q:=Q) (r:=t.1) N (f Q t.1) t.2
  have debt := centres q p pp pc kind req o
  have r0 : 0≤rationalError N := by unfold rationalError;positivity
  have e0 : 0≤(error N)^2 := sq_nonneg _
  have ηsq : η^2≤1 := by simpa using pow_le_pow_left₀ ηp.le η1 2
  have ηcost : 2+4*η^2≤6 := by linarith only [ηsq]
  have Eavg : avg q M E≤ε/150+6*rationalError N := debt.trans
    (add_le_add ηDeb (mul_le_mul_of_nonneg_right ηcost r0))
  have roughBound : avg q M (fun Q t=>(S Q t/m)^2)≤
      2*avg q M E+8 := by
    have v := avgMono (q:=q) (M:=M) (f:=fun Q t=>(S Q t/m)^2)
       (g:=fun Q t=>2*E Q t+8) (by
      intro Q hQ t _
      have cap := biasCap M32 hQ
      have b := pow_le_pow_left₀ cap.1 cap.2 2
      change (S Q t/m)^2≤2*(S Q t/m-bias M Q)^2+8
      nlinarith only [b,sq_nonneg ((S Q t/m-bias M Q)-bias M Q)])
    rw [avgAdd,avgScale] at v
    exact v.trans (add_le_add_right (avgConst (by norm_num) env) _)
  have Ers := residualLaw n q p deg pp np pc kind req rough B₂ mon irr bd base o
  obtain ⟨cap0,capB⟩ := envelope q p pp kind req o
  have rs : avg q M (fun Q t=>W Q t*QL Q t (fun x=>(T Q t x/m)^2))≤
      2*PrintedAuxiliaryEnvelopePrice.factor^2*(D N)^(-7*B N) := by
    have eq (Q : ℕ) (t : ℕ×ZMod q) :
        W Q t*QL Q t (fun x=>(T Q t x/m)^2) =
          (1/m^2)*(W Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2
            (fun z=>(T Q t (some z))^2)) := by
      dsimp only [QL]
      rw [AuxiliaryCompletedLaw.ofZero _ _ _ _ (by simp [T,residual,observed])]
      have id : (fun z : Fin (n+2)→ℤ=>(T Q t (some z)/m)^2)=
          (fun z=>(1/m^2)*(T Q t (some z))^2) := by funext;ring
      rw [id,AuxiliaryCompletedLaw.finiteScale]
      ring
    simp only [eq,avgScale]
    apply (mul_le_mul_of_nonneg_left Ers.2 (div_nonneg zero_le_one (sq_nonneg m))).trans
    have sq := pow_le_pow_left₀ cap0 capB 2
    calc
      _ ≤ (1/m^2)*(2*(D N)^(-7*B N)*(PrintedAuxiliaryEnvelopePrice.factor*m)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq
          (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)))
          (div_nonneg zero_le_one (sq_nonneg m))
      _ = _ := by field_simp [m0.ne']
  have point (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      W Q t*QL Q t (fun x=>(Z Q t.1 t.2 x/m-bias M Q)^2)≤
        3*(W Q t*QL Q t (fun x=>(T Q t x/m)^2)+
          9*(error N)^2*(S Q t/m)^2+3*E Q t) := by
    have ha := (mem_product.mp (mem_filter.mp ht).1).1
    have ad : q=1 ∨ admissible q Q t.1 t.2 := by
      rcases kind with eq|⟨pr,_⟩
      · exact Or.inl eq
      · letI : Fact q.Prime := ⟨pr⟩
        exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))
    obtain ⟨wlower,wupper,_⟩ := tape n q Q t.1 deg (caps q p q0 pp req).2.1
      (kind.imp_right (fun h=>⟨h.1,qLarge.trans_le h.2⟩)) (f Q t.1) t.2 ad (fun _=>0) (by simp)
    have wp : 0<mass (Q:=Q) (r:=t.1) N (f Q t.1) t.2 :=
      (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr q0))).trans_le wlower
    have w0 : 0≤W Q t := mul_nonneg (Nat.cast_nonneg q) wp.le
    have proxyL2 : QL Q t (fun x=>(U Q t x/m-S Q t/m)^2)≤3*(error N)^2*(S Q t/m)^2 := by
      let T₀ := PrintedAuxiliarySiteCentre.points R (N:=N) q p Q t.1 t.2
      by_cases nonempty : T₀.Nonempty
      · obtain ⟨_,Sp,pr⟩ := proxyLaw n q p Q t.1 deg pp kind req hQ ha B₂ base t.2 ad o 2
          (PhysicalLateAuxiliaryJointProxy.twoOrder N) nonempty
        change 0<S Q t at Sp
        change QL Q t (fun x=>|(U Q t x)/(S Q t)-1|^2)≤3*(error N)^2 at pr
        have eq : (fun x=>(U Q t x/m-S Q t/m)^2)=
            (fun x=>(S Q t/m)^2*|(U Q t x)/(S Q t)-1|^2) := by
          funext x
          rw [sq_abs]
          field_simp [m0.ne',Sp.ne'] <;> ring
        rw [eq]
        dsimp only [QL]
        rw [AuxiliaryCompletedLaw.scale]
        exact (mul_le_mul_of_nonneg_left pr (sq_nonneg _)).trans_eq (by ring)
      · have zz := not_nonempty_iff_eq_empty.mp nonempty
        change PrintedAuxiliarySiteCentre.points R (N:=N) q p Q t.1 t.2=∅ at zz
        have s0 : S Q t=0 := by simp only [S,siteSum,zz,sum_empty]
        have u0 (x) : U Q t x=0 := by simp only [U,proxy,zz,sum_empty]
        simp only [u0,s0,zero_div,sub_self,zero_pow (by decide : 2≠0),QL,AuxiliaryCompletedLaw.constant,mul_zero,le_refl]
    have pointwise := AuxiliaryCompletedLaw.mono jp (f Q t.1) t.2 wp
      (fun x=>PhysicalLateCountArithmetic.energy (S:=S Q t) (b:=bias M Q) (m:=m)
        (decomposition N R p f o.ask Q t.1 t.2 x))
    rw [AuxiliaryCompletedLaw.scale,AuxiliaryCompletedLaw.add,AuxiliaryCompletedLaw.add,
      AuxiliaryCompletedLaw.constant] at pointwise
    have b := mul_le_mul_of_nonneg_left pointwise w0
    change _≤W Q t*(3*(QL Q t (fun x=>(U Q t x/m-S Q t/m)^2)
      +QL Q t (fun x=>(T Q t x/m)^2)+E Q t)) at b
    change W Q t≤3 at wupper
    have pr := (mul_le_mul_of_nonneg_left proxyL2 w0).trans
      (mul_le_mul_of_nonneg_right wupper (mul_nonneg (mul_nonneg (by norm_num) e0) (sq_nonneg _)))
    have er := mul_le_mul_of_nonneg_right wupper (show 0≤E Q t from sq_nonneg _)
    exact b.trans (by nlinarith only [pr,er])
  have av := avgMono (q:=q) (M:=M) point
  rw [avgScale,avgAdd,avgAdd,avgScale q M (9*(error N)^2),avgScale q M 3 E] at av
  refine ⟨m0,av.trans ?_⟩
  -- The centre error can be taken arbitrarily small. The scalar price uses an
  -- absolute bound for the site sum, chosen at a fixed tolerance if necessary.
  have Er : avg q M E≤ε/150+6*(ε/2400) := Eavg.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ((le_of_lt rare).trans (min_le_right _ _)) (by norm_num)) _)
  have sample : avg q M (fun Q t=>(S Q t/m)^2)≤2*(ε/150+6*(ε/2400))+8 :=
    roughBound.trans (by linarith only [Er])
  have P := mul_le_mul_of_nonneg_left sample (mul_nonneg (by norm_num : (0:ℝ)≤9) e0)
  have sig' : 2*PrintedAuxiliaryEnvelopePrice.factor^2*(D N)^(-7*B N)<ε/12 := sig
  have h := rs.trans sig'.le
  have enough : (error N)^2≤ε/10000 := (le_of_lt err).trans (min_le_right _ _)
  have e1 : (error N)^2≤1/100 := (le_of_lt err).trans (min_le_left _ _)
  nlinarith only [P,h,Er,enough,e1,mul_le_mul_of_nonneg_right e1 ep.le]

end PrintedAuxiliaryCountLimit
#print axioms PrintedAuxiliaryCountLimit.unnormalized
