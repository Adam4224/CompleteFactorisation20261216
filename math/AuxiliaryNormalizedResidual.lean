module

public import AuxiliaryEnvelopeAtPoint

@[expose] public section

/-! Astra 6.2. The rationally sufficient part of the original field
measure, normalized by the sum of its realized point references. -/
noncomputable section
namespace AuxiliaryNormalizedResidual
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra FifthIncomingPublic
open OriginalMainCalibration AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales ActualFieldDegree AuxiliaryOriginalMoment
open AuxiliaryTaggedPoints (points)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySquareExpansion (mass)
open AuxiliaryPointDensity (radius)
open scoped Topology BigOperators Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem nonneg {n q Q r N : ℕ} (jp : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (g : (Fin (n+2)→ℤ)→ℝ) (pos : ∀x,0≤g x) :
    0≤mass (Q:=Q) (r:=r) N f s ∧ 0≤finite (Q:=Q) (r:=r) N f s g := by
  have nn (a : (Fin (n+2)→ℤ)→ℝ) (h : ∀x,0≤a x) : 0≤FifthOwnFieldCount.finiteMean (noise N) N.size (n+2) a := by
    rw [←FifthOwnFieldCount.meanZero (noise N) N.size (n+2)]
    exact FifthOwnFieldCount.meanMono (Nat.pow_pos (by decide)) jp _ _ h
  by_cases eq : q=1
  · simp only [mass,finite,if_pos eq];exact ⟨zero_le_one,nn g pos⟩
  · let S := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    have mask (a : (Fin (n+2)→ℤ)→ℝ) (h : ∀x,0≤a x) := nn (S.indicator a)
      (fun x=>by by_cases hx : x∈S <;> simp [Set.indicator,hx,h])
    have z := mask (fun _=>1) (fun _=>zero_le_one)
    have v := mask g pos
    simp only [mass,finite,ite_eq_right eq,OriginalSignedRootTape.finiteMean,OriginalSignedRootTape.finiteMass]
    simp only [S,FifthOwnFieldCount.finiteMean] at v z
    exact ⟨z,div_nonneg v z⟩

theorem integrated {q M : ℕ} [NeZero q] {L C κ : ℝ} (lp : 0<L) (cp : 0<C)
    (T R : ℕ→(ℕ×ZMod q)→ℝ) (G : ℕ→(ℕ×ZMod q)→Prop) [∀Q t,Decidable (G Q t)]
    (r0 : ∀Q∈fieldPrimes M,∀t∈AuxiliaryTaggedEnergy.labels q M Q,0≤R Q t)
    (low : ∀Q∈fieldPrimes M,∀t∈AuxiliaryTaggedEnergy.labels q M Q,G Q t → L≤C*T Q t)
    (energy : avg q M R≤κ*L^2) :
    avg q M (fun Q t=>if G Q t then R Q t/(T Q t)^2 else 0)≤κ*C^2 := by
  let c := C^2/L^2
  have lc := sq_pos_of_pos lp
  have cp0 : 0≤c := div_nonneg (sq_nonneg _) lc.le
  calc
    _ ≤ avg q M (fun Q t=>c*R Q t) := by
      apply avgMono
      intro Q hQ t ht
      have z := r0 Q hQ t ht
      by_cases ok : G Q t
      · rw [if_pos ok]
        have u := low Q hQ t ht ok
        have tp := pos_of_mul_pos_right (lp.trans_le u) cp.le
        have pay := pow_le_pow_left₀ lp.le u 2
        rw [mul_pow] at pay
        have h : 1/(T Q t)^2≤c := (div_le_div_iff₀ (sq_pos_of_pos tp) lc).mpr (by simpa using pay)
        exact (show R Q t/(T Q t)^2=R Q t*(1/(T Q t)^2) by ring).le.trans
          ((mul_le_mul_of_nonneg_left h z).trans_eq (mul_comm _ _))
      · rw [if_neg ok];exact mul_nonneg cp0 z
    _ = c*avg q M R := avgScale _ _ _ _
    _ ≤ c*(κ*L^2) := mul_le_mul_of_nonneg_left energy cp0
    _ = _ := by dsimp only [c];field_simp [lp.ne'] <;> ring

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (height d N) B₂) (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let V := alphabet d (value R.width) N
    let y := alphabet mainD a N
    let m := AuxiliaryTwentyReferences.ref R N q p
    let F := fun Q r v x=>AuxiliaryOriginalPair.residual N (FifthSourceUnit.step Q r v).natAbs o.ask
      (radius d N q Q r v) (FifthChildPointCase.value q Q r (base.form Q r) v x)
    let Z := fun Q r s x=>∑v∈points q p y M V Q r s,F Q r v x
    let W := fun Q (t : ℕ×ZMod q)=>(q:ℝ)*mass (Q:=Q) (r:=t.1) N (base.form Q t.1) t.2
    let V₂ := fun Q (t : ℕ×ZMod q)=>W Q t*finite (Q:=Q) (r:=t.1) N (base.form Q t.1) t.2 (fun x=>(Z Q t.1 t.2 x)^2)
    let S := fun Q (t : ℕ×ZMod q)=>∑v∈points q p y M V Q t.1 t.2,AuxiliaryLocalCount.density N q Q t.1 o.ask v
    avg q M (fun Q t=>if m/2≤count q p y M V Q t then V₂ Q t/(S Q t)^2 else 0)≤
      2*(D N)^(-7*B N)*(2*AuxiliaryOuterBand.factor ω)^2 := by
  filter_upwards [AuxiliaryLocalCount.original rh grh row ω ω0,AuxiliaryEnvelopeAtPoint.original rh grh row ω ω0,
    AuxiliaryActualBudget.trueReference rh row,InputDegreeScale.sizeTop.eventually_gt_atTop 0] with N square env masslow jp
  intro n q p inst deg pp tag pc cond req rough B₂ mon irr bd base o M V y m F Z W V₂ S
  let b := AuxiliaryLocalCount.envelope R N q p o.ask
  let C := AuxiliaryOuterBand.factor ω
  have cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have law := square n q p deg pp tag pc cond req rough B₂ mon irr bd base o
  have mp : 0<m := (exp_pos _).trans_le (masslow q p pp cond req)
  have lp : 0<m*b := (exp_pos _).trans_le law.1
  have bp := pos_of_mul_pos_right lp mp.le
  apply integrated lp (mul_pos (by norm_num : (0:ℝ)<2) cp) S V₂ (fun Q t=>m/2≤count q p y M V Q t) ?_ ?_ law.2
  · intro Q _ t _
    obtain ⟨w0,z0⟩ := nonneg (Q:=Q) (r:=t.1) jp (base.form Q t.1) t.2 (fun x=>(Z Q t.1 t.2 x)^2) (fun _=>sq_nonneg _)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) w0) z0
  · intro Q hQ t ht good
    have hr : t.1∈offsets M := (mem_product.mp (mem_filter.mp ht).1).1
    let P := points q p y M V Q t.1 t.2
    have sum := sum_le_sum (s:=P) (fun v hv=>env q p pp cond req o Q hQ t.1 hr t.2 v hv)
    simp only [sum_const,nsmul_eq_mul,←mul_sum] at sum
    change (P.card:ℝ)*b≤C*S Q t at sum
    change m/2≤(P.card:ℝ) at good
    have two : m≤2*(P.card:ℝ) := by linarith only [good]
    calc
      m*b ≤ (2*(P.card:ℝ))*b := mul_le_mul_of_nonneg_right two bp.le
      _ = 2*((P.card:ℝ)*b) := by ring
      _ ≤ 2*(C*S Q t) := mul_le_mul_of_nonneg_left sum (by norm_num)
      _ = _ := by ring

end AuxiliaryNormalizedResidual
#print axioms AuxiliaryNormalizedResidual.original
