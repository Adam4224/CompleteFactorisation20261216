module

public import PhysicalLateAuxiliaryProxyTail
public import LateAuxiliaryResidualRates
public import AuxiliaryCleanTape

@[expose] public section

/-! Astra 6.2. The finite proxy error integrated over the actual marked field law. -/
noncomputable section
namespace PhysicalLateAuxiliaryJointProxy
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryProjectionReference (weightedReference)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open AuxiliaryCompletedLaw (expectation)
open OriginalMainProxyConcentration (order error)
open LateAuxiliaryPhysicalCentre (siteSum)
open PhysicalLateAuxiliaryProxyFluctuation (observable)
open PhysicalLateAuxiliaryProxyTail (fail)
open AuxiliaryOriginalMoment (avg avgScale)
open scoped Classical Topology BigOperators
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000

theorem twoOrder (N : ℕ) : 2≤order N := by
  have b : (10:ℝ)^3≤B N:=pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_right (Nat.cast_nonneg _)) 3
  have k : 1000*B N≤(order N:ℝ):=Nat.le_ceil _
  exact Nat.cast_le.mp (by push_cast;linarith only [b,k] : ((2:ℕ):ℝ)≤(order N:ℝ))

theorem marked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=fieldDegree j N → 0<p → p.Coprime q →
    baseCut j N≤q → requests j R N q p →
    ∀(B₂ : Polynomial (ZMod 2)) (base : BaseFamily N n (fieldHeight j N) B₂)
    (large : 64≤N.size) (o : Mode (parentExp j R N) (exponent j R N) ω ω0),
    let f:=base.form
    let M:=fieldHeight j N
    let d:=weightedReference q p o.ask
    let S:=fun Q a (s : ZMod q)=>siteSum q p Q a s o.ask
    let U:=fun Q a s (xs : List (Option ℤ))=>observable p Q a s (f Q a) o.ask (some (PhysicalFiniteSampler.decode (n+2) xs))
    let ν:=markedMean (AuxiliaryActualRootLaw.sampler N large) M f (q:=q)
    let mass:=ν (fun _ _ _ _=>1)
    0<d ∧ 0<mass ∧
    ν (fun Q a s xs=>fail (S Q a s) (U Q a s xs))/mass≤3*(D N)^(-7*B N) ∧
    ν (fun Q a s xs=>(U Q a s xs/d-S Q a s/d)^2)/mass≤14976*(error N)^2:=by
  have h:=(scalePos late (first j)).1
  filter_upwards [PhysicalLateAuxiliaryProxyTail.field rh grh late row ω ω0,
    PhysicalLateAuxiliaryProxyFluctuation.field rh grh late row ω ω0,
    LateAuxiliaryResidualRates.siteMoments rh grh late row ω ω0,
    LateAuxiliaryMarkNormalization.original rh late,LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) h).eventually_gt_atTop 2,
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0] with N tail energy sites mark tape caps y2 comp
  intro n q p inst deg pp pc yq req B₂ base large o f M d S U ν mass
  let u:=AuxiliaryActualRootLaw.sampler N large
  have cond : q=1 ∨ q.Prime ∧ baseCut j N≤q:=Or.inr ⟨inst.out,yq⟩
  have dp : 0<d:=(exp_pos _).trans_le (comp q p pp cond req o)
  have qc:=(caps q p inst.out.pos pp req).2.1
  have q2 : 2<q:=y2.trans_le yq
  have pos (Q : ℕ) (_hQ : Q∈fieldPrimes M) (a : ℕ) (_ha : a∈offsets M) (s : ZMod q) (adm : admissible q Q a s) :
      0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N (f Q a) s:=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr inst.out.pos))).trans_le
      (tape n q Q a deg qc (Or.inr ⟨inst.out,q2⟩) (f Q a) s (Or.inr adm) (fun _=>0) (by simp)).1
  obtain ⟨ml,_,norm⟩:=mark n q deg yq qc large f
  have mp : 0<mass:=(by norm_num : (0:ℝ)<1/8).trans_le ml
  let c:=3*(D N)^(-7*B N)
  let k:=3*(error N)^2
  have k0 : 0≤k:=mul_nonneg (by norm_num) (sq_nonneg _)
  let V:=fun Q a (s : ZMod q)=>observable p Q a s (f Q a) o.ask
  have tc:=PhysicalAuxiliaryObservedMix.markedAbove large f
    (fun Q a s x=>fail (S Q a s) (V Q a s x)) (fun _ _ _=>c) pos
    (fun Q hQ a ha s adm=>tail n q p Q a deg pp cond req hQ ha B₂ base s (Or.inr adm) o)
  have sc:=scaleOnMarks u M f c (fun _ _ (_ : ZMod q) _=>(1:ℝ))
  simp only [mul_one] at sc
  have ts : ν (fun Q a s xs=>fail (S Q a s) (U Q a s xs))≤c*mass:=tc.trans_eq sc
  refine ⟨dp,mp,(div_le_iff₀ mp).mpr ts,?_⟩
  have ec:=PhysicalAuxiliaryObservedMix.markedAbove large f
    (fun Q a s x=>(V Q a s x/d-S Q a s/d)^2) (fun Q a s=>k*(S Q a s/d)^2) pos
    (fun Q hQ a ha s adm=>by
      simpa only [sq_abs] using (energy n q p Q a deg pp cond req hQ ha B₂ base s (Or.inr adm) o 2
        (by decide) (twoOrder N)).2)
  let H:=fun Q (t : ℕ×ZMod q)=>(S Q t.1 t.2)^2
  let K:=k/d^2
  have K0 : 0≤K:=div_nonneg k0 (sq_nonneg _)
  have normed:=norm (fun Q t=>K*H Q t) (fun Q _ t _=>mul_nonneg K0 (sq_nonneg _))
  rw [avgScale] at normed
  have se : avg q M H≤208*d^2:=(sites q p pp pc cond req o).2
  have func : (fun Q a (s : ZMod q) (_xs : List (Option ℤ))=>k*(S Q a s/d)^2)=fun Q a s _=>K*H Q (a,s):=by
    funext Q a s xs;dsimp only [K,H];ring
  change _≤ν _ at ec
  rw [func] at ec
  exact (div_le_div_of_nonneg_right ec mp.le).trans (normed.trans (calc
    _ ≤ 24*(K*(208*d^2)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left se K0) (by norm_num)
    _ = _:=by dsimp only [K,k];field_simp [dp.ne'] <;> ring))

end PhysicalLateAuxiliaryJointProxy
#print axioms PhysicalLateAuxiliaryJointProxy.marked
