module

public import PhysicalLateAuxiliaryJointProxy

@[expose] public section

/-! Astra 6.2. Integration on the unmarked finite law, including an exhausted word. -/
noncomputable section
namespace PhysicalLateAuxiliaryOwnProxy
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
open PhysicalAuxiliaryObservedMix (observation)
open AuxiliaryOriginalMoment (avg avgScale)
open AuxiliaryCleanTape (tapeMean)
open scoped Classical Topology BigOperators
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000

theorem average {M : ℕ} (G : ℕ→ℕ→ZMod 1→ℝ) :
    avg 1 M (fun Q t=>G Q t.1 t.2)=originalMean M (fun Q a=>G Q a 0):=by
  have eq : (fun Q (t : ℕ×ZMod 1)=>G Q t.1 t.2) = fun Q t=>G Q t.1 0:=by
    funext Q t;rw [Subsingleton.elim t.2 (0:ZMod 1)]
  rw [eq]
  exact AuxiliaryCleanTape.avgOne (fun Q a=>G Q a 0)

theorem lift {n N M : ℕ} (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (F : ℕ→ℕ→Option (Fin (n+2)→ℤ)→ℝ) (G : ℕ→ℕ→ℝ)
    (bound : ∀Q∈fieldPrimes M,∀a∈offsets M,expectation (Q:=Q) (r:=a) N (f Q a) (0:ZMod 1) (F Q a)≤G Q a) :
    tapeMean (AuxiliaryActualRootLaw.sampler N large) M (n+2) (fun Q a xs=>F Q a (observation (n+2) xs))
      ≤originalMean M G:=by
  rw [AuxiliaryCleanTape.tapeEq]
  apply originalMono
  intro Q hQ a ha
  rw [PhysicalAuxiliaryObservedMix.unmarked (Q:=Q) (r:=a) ((by decide : 0<64).trans_le large) (f Q a) (0:ZMod 1)]
  exact bound Q hQ a ha

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n p : ℕ),n+2=fieldDegree j N → 0<p → requests j R N 1 p →
    ∀(B₂ : Polynomial (ZMod 2)) (base : BaseFamily N n (fieldHeight j N) B₂)
    (large : 64≤N.size) (env : 0<envSize (fieldHeight j N)) (o : Mode (parentExp j R N) (exponent j R N) ω ω0),
    let f:=base.form
    let M:=fieldHeight j N
    let d:=weightedReference 1 p o.ask
    let S:=fun Q a=>siteSum 1 p Q a (0:ZMod 1) o.ask
    let U:=fun Q a (xs : List (Option ℤ))=>observable p Q a (0:ZMod 1) (f Q a) o.ask (observation (n+2) xs)
    let ν:=tapeMean (AuxiliaryActualRootLaw.sampler N large) M (n+2)
    0<d ∧ ν (fun Q a xs=>fail (S Q a) (U Q a xs))≤3*(D N)^(-7*B N) ∧
    ν (fun Q a xs=>(U Q a xs/d-S Q a/d)^2)≤624*(error N)^2:=by
  filter_upwards [PhysicalLateAuxiliaryProxyTail.field rh grh late row ω ω0,
    PhysicalLateAuxiliaryProxyFluctuation.field rh grh late row ω ω0,
    LateAuxiliaryResidualRates.siteMoments rh grh late row ω ω0,
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0] with N tail energy sites comp
  intro n p deg pp req B₂ base large env o f M d S U ν
  have dp : 0<d:=(exp_pos _).trans_le (comp 1 p pp (Or.inl rfl) req o)
  let c:=3*(D N)^(-7*B N)
  let k:=3*(error N)^2
  let V:=fun Q a=>observable p Q a (0:ZMod 1) (f Q a) o.ask
  have tc:=lift large f (fun Q a x=>fail (S Q a) (V Q a x)) (fun _ _=>c)
    (fun Q hQ a ha=>tail n 1 p Q a deg pp (Or.inl rfl) req hQ ha B₂ base 0 (Or.inl rfl) o)
  refine ⟨dp,tc.trans_eq (FifthOwnRationalPopulation.meanConst M env c),?_⟩
  have ec:=lift large f (fun Q a x=>(V Q a x/d-S Q a/d)^2) (fun Q a=>k*(S Q a/d)^2)
    (fun Q hQ a ha=>by
      simpa only [sq_abs] using (energy n 1 p Q a deg pp (Or.inl rfl) req hQ ha B₂ base 0 (Or.inl rfl) o 2
        (by decide) (PhysicalLateAuxiliaryJointProxy.twoOrder N)).2)
  have se : originalMean M (fun Q a=>(S Q a)^2)≤208*d^2:=by
    have z := (sites 1 p pp (Nat.coprime_one_right p) (Or.inl rfl) req o).2
    rw [average (fun Q a s=>(siteSum 1 p Q a s o.ask)^2)] at z
    exact z
  have K0 : 0≤k/d^2:=div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  have id : (fun Q a=>k*(S Q a/d)^2)=(fun Q a=>(k/d^2)*(S Q a)^2):=by funext Q a;ring
  rw [id,originalScale] at ec
  apply ec.trans ((mul_le_mul_of_nonneg_left se K0).trans_eq ?_)
  dsimp only [k]
  field_simp [dp.ne'] <;> ring
end PhysicalLateAuxiliaryOwnProxy
#print axioms PhysicalLateAuxiliaryOwnProxy.original
