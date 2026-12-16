module

public import NativeAuxiliaryThirdTail
public import DisplayedAuxiliaryLocalBudget
public import DisplayedAuxiliaryConditionalSquare

@[expose] public section

/-! Astra 6.2. The true one-third tail on a prescribed displayed rational fibre. -/
noncomputable section
namespace DisplayedAuxiliaryGoodThird
open NativeAuxiliaryThirdTail (indicator failThird centered)
open FifthOwnRationalPopulation (mesh)
open AuxiliaryObservedHalfTail (proxyPrices)
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySquareExpansion (mass)
open AuxiliaryCompletedLaw (expectation observed)
open AuxiliaryPrintedNativeMoments (hits weight)
open OriginalMainProxyConcentration (order error)
open AuxiliaryCompletedLaw
open scoped Classical BigOperators Topology
set_option maxRecDepth 13000
set_option maxHeartbeats 6500000



theorem six (K : ℝ) : ∀ᶠ N : ℕ in atTop,K*(D N)^(-6*B N)≤(D N)^(-3*B N)/2 := by
  filter_upwards [Dtop.eventually_ge_atTop (2*K),OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1,geometry] with N big h g
  have dp:=zero_lt_one.trans_le g.1
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  calc
    _ = (2*K)*(D N)^(-6*B N) := by ring
    _ ≤ (D N)*(D N)^(-6*B N) := mul_le_mul_of_nonneg_right big (rpow_nonneg dp.le _)
    _ = (D N)^(1+ -6*B N) := by rw [rpow_add dp,rpow_one]
    _ ≤ _ := rpow_le_rpow_of_exponent_le g.1 (by linarith only [h])

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) (L : ℝ) (L1 : 1≤L) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let f := base.form
    let Z := hits R N p f o.ask
    let m:=AuxiliaryTwentyReferences.ref R N q p
    let V:=alphabet d (value R.width) N
    let y:=alphabet mainD a N
    ∀Q∈fieldPrimes M,∀t∈labels q M Q,
    m/2≤count q p y M V Q t → count q p y M V Q t≤L*m →
    AuxiliaryClosePairs.count N q p y M V Q t≤L*m^2/(mesh N:ℝ) →
    indicator (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2)≤(D N)^(-3*B N)/2 := by
  let C:=AuxiliaryOuterBand.factor ω
  let C₀:=(3*L+L^2)*(2*C)^2
  filter_upwards [DisplayedAuxiliaryConditionalSquare.raw rh grh row ω ω0,DisplayedAuxiliaryLocalBudget.prices,
    AuxiliaryEnvelopeAtPoint.original rh grh row ω ω0,AuxiliaryProxyConcentration.field rh grh row ω ω0,proxyPrices,
    AuxiliaryActualBudget.trueReference rh row,AuxiliaryFiniteTransfer.original row,requestCaps row,
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1,
    geometry,six (1024*C₀+2)] with N signed prices env proxy moments refLower tape caps qmin jp B1 geo fee
  intro n q p inst deg pp tag pc kind req rough B₂ mon irr bd base o M f Z m V y Q hQ t ht enough nodes pairs
  let P := AuxiliaryTaggedPoints.points q p y M V
  let d₀ := fun Q r v=>AuxiliaryLocalCount.density N q Q r o.ask v
  let h := fun Q r v=>(FifthSourceUnit.step Q r v).natAbs
  let X := fun Q r v=>AuxiliaryPointDensity.radius d N q Q r v
  let F := fun Q r v c=>AuxiliaryOriginalPair.residual N (h Q r v) o.ask
    (X Q r v) (FifthChildPointCase.value q Q r (f Q r) v c)
  let A := fun Q r v c=>AuxiliaryPrintedNativeMoments.proxy N (h Q r v) o.ask
    (X Q r v) (FifthChildPointCase.value q Q r (f Q r) v c)
  let FS := fun Q (t : ℕ×ZMod q) c=>∑v∈P Q t.1 t.2,F Q t.1 v c
  let S := fun Q (t : ℕ×ZMod q)=>∑v∈P Q t.1 t.2,d₀ Q t.1 v
  let W:=weight (q:=q) N f
  let k:= order N
  let ρ:=(D N)^(-7*B N)
  let δ:=(D N)^(-6*B N)
  let b:=AuxiliaryLocalCount.envelope R N q p o.ask
  have raw:= signed n q p deg pp tag pc kind req rough B₂ mon irr bd base o
  have mpop : 0<m := (exp_pos _).trans_le (refLower q p pp kind req)
  have bp : 0<b := pos_of_mul_pos_right ((exp_pos _).trans_le raw.1) mpop.le
  have cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have C0 : 0≤C₀:=mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans L1)) (sq_nonneg _)) (sq_nonneg _)
  have qp:=NeZero.pos q
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qY := (caps q p qp pp req).2.1
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have qKind' : q=1 ∨ q.Prime := kind.imp_right And.left
  have k1 : 1≤k:=moments.1
  have label (Q : ℕ) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      t.1∈offsets M ∧ (q=1 ∨ admissible q Q t.1 t.2) ∧
      0<mass (Q:=Q) (r:=t.1) N (f Q t.1) t.2 ∧ W Q t≤3 := by
    have hr : t.1∈offsets M := (mem_product.mp (mem_filter.mp ht).1).1
    have adm : q=1 ∨ admissible q Q t.1 t.2 := by
      rcases qKind' with eq|pr
      · exact Or.inl eq
      · letI : Fact q.Prime := ⟨pr⟩
        exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))
    have data := tape n q Q t.1 deg qY qKind (f Q t.1) t.2 adm (fun _=>0) (by simp)
    exact ⟨hr,adm,(div_pos zero_lt_one (mul_pos (by norm_num) qr)).trans_le data.1,data.2.1⟩
  obtain ⟨hr,adm,mp,_⟩ := label Q t ht
  have per:= sum_le_sum (s:=P Q t.1 t.2) (fun v hv=>env q p pp kind req o Q hQ t.1 hr t.2 v hv)
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at per
  change ((P Q t.1 t.2).card:ℝ)*b≤C*S Q t at per
  have lower : m*b≤(2*C)*S Q t := calc
    _ ≤ (2*((P Q t.1 t.2).card:ℝ))*b := mul_le_mul_of_nonneg_right (by change m/2≤((P Q t.1 t.2).card:ℝ) at enough;linarith only [enough]) bp.le
    _ = 2*(((P Q t.1 t.2).card:ℝ)*b) := by ring
    _ ≤ 2*(C*S Q t) := mul_le_mul_of_nonneg_left per (by norm_num)
    _ = _ := by ring
  have posD:=zero_le_one.trans geo.1
  have residual:=DisplayedAuxiliaryLocalBudget.normalize (rpow_nonneg posD _) (rpow_nonneg posD _) mpop bp
    (mul_pos (by norm_num : (0:ℝ)<2) cp) L1 (Nat.cast_nonneg _) nodes pairs lower
    (prices.2.2 (m*b) raw.1) prices.1 prices.2.1 (raw.2 Q hQ t ht).2.2
  let Z₀ := Z Q t.1 t.2
  let fa := f Q t.1
  let expect := expectation (Q:=Q) (r:=t.1) N fa t.2
  let μ := expect (observed Z₀)
  have obsMean : μ=finite (Q:=Q) (r:=t.1) N fa t.2 Z₀ :=
    AuxiliaryCompletedLaw.ofZero N fa t.2 (observed Z₀) rfl
  have eq : indicator (Q:=Q) (r:=t.1) N fa t.2 Z₀=expect (fun x=>failThird μ (observed Z₀ x)) := by
    unfold indicator
    rw [←obsMean]
  have Sn : (P Q t.1 t.2).Nonempty := card_pos.mp (Nat.cast_pos.mp ((half_pos mpop).trans_le enough : (0:ℝ)<(P Q t.1 t.2).card))
  let A₀ := fun x=>∑v∈P Q t.1 t.2,observed (A Q t.1 v) x
  let F₀ := observed (FS Q t)
  have decomp (x : Option (Fin (n+2)→ℤ)) : observed Z₀ x=A₀ x+F₀ x := by
    cases x
    · simp only [A₀,F₀,observed,Option.elim,sum_const_zero,zero_add]
    · dsimp only [Z₀,Z,hits,observed,Option.elim,A₀,F₀,FS]
      rw [←sum_add_distrib]
      exact sum_congr rfl (fun v _=>by dsimp only [A,F,AuxiliaryPrintedNativeMoments.proxy];ring)
  have p1 := proxy n q p Q t.1 deg pp kind req hQ hr B₂ base t.2 adm o 1 k1 Sn
  have pk := proxy n q p Q t.1 deg pp kind req hQ hr B₂ base t.2 adm o k le_rfl Sn
  have small := p1.2.2
  simp only [pow_one] at small
  have first : expect (fun a=>|A₀ a/S Q t-1|)≤1/64 := small.trans moments.2.1
  have second : expect (fun a=>|A₀ a/S Q t-1|^k)≤3*(error N)^k := pk.2.2
  have chose := NativeAuxiliaryThirdTail.centered fa t.2 jp mp (S Q t) pk.2.1
    (observed Z₀) A₀ F₀ decomp k (3*(error N)^k) first second
  have re :
      expect (fun a=>(F₀ a/S Q t)^2)=
        finite (Q:=Q) (r:=t.1) N fa t.2 (fun x=>(FS Q t x)^2)/(S Q t)^2 := by
    dsimp only [expect]
    rw [AuxiliaryCompletedLaw.ofZero N fa t.2 _ (by simp only [F₀,observed,Option.elim,zero_div,zero_pow (by decide : (2:ℕ)≠0)])]
    simp only [F₀,observed,Option.elim,div_pow]
    have eq' : (fun x=>(FS Q t x)^2/(S Q t)^2)=
        (fun x=>((S Q t)^2)⁻¹*(FS Q t x)^2) := by
      funext x
      rw [div_eq_mul_inv,mul_comm]
    rw [eq',AuxiliaryCompletedLaw.finiteScale,div_eq_mul_inv,mul_comm]
  change expect (fun x=>failThird μ (observed Z₀ x))≤
    1024*expect (fun x=>(F₀ x/S Q t)^2)+(8:ℝ)^k*(3*(error N)^k) at chose
  rw [re] at chose
  have bnd : finite (Q:=Q) (r:=t.1) N fa t.2 (fun x=>(FS Q t x)^2)/(S Q t)^2≤C₀*ρ := residual
  have seven : ρ≤δ:=rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1])
  rw [eq]
  exact chose.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (bnd.trans (mul_le_mul_of_nonneg_left seven C0)) (by norm_num)) moments.2.2).trans
    ((by ring : 1024*(C₀*δ)+2*δ=(1024*C₀+2)*δ).le.trans fee))

end DisplayedAuxiliaryGoodThird
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryGoodThird.original
