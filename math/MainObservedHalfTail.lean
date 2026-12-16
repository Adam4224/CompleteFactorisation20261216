module

public import MainOriginalHalfTail
public import MainFibreConditionalTail

@[expose] public section

/-! Astra 6.2. Half-mean concentration of the observed count on the
original normalized field-and-root measure at every internal main step. -/
noncomputable section
namespace MainObservedHalfTail
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) (third : Bool := false) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ:=printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let u:=originalSampler N large sp
    let f:=fieldForm A
    let Z:=MainOriginalFibreMoment.hits (e:=e) (q:=q) N θ A o.ask
    let μ:=fun Q r (s : ZMod q)=>finiteMean N.size (ShortScorePhysicalWidth.sigma N)
       (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) (Z Q r s)
    let m₀:=markedMean u (M N) f (fun _ _ (_ : ZMod q) _=>1)
    let raw:=markedMean u (M N) f (fun Q r s xs=>if μ Q r s/(if third then 3 else 2) <
      |Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)-μ Q r s| then 1 else 0)
    raw≤(3+MainMarkedGridException.constant)*(D N)^(-6*B N) ∧ raw/m₀≤(D N)^(-3*B N) := by
  filter_upwards [MainOriginalHalfTail.fromGood rh grh ω ω0 third,MainFibreConditionalTail.original rh grh ω ω0 third] with
    N transfer localTail
  intro n e q deg elo ehi pr qlo qhi rough θ o A large sp u f Z _μ _m₀
  letI : Fact q.Prime := ⟨pr⟩
  apply transfer n e q deg elo ehi pr qlo qhi rough o A large sp
  intro Q hQ r hr s hs good
  let V:=internalWidth N e
  let m:=childReference q (y N) (M N) V
  have low : m/2≤(childCount q (y N) (M N) V Q r s:ℝ) :=
    le_of_not_gt (fun h=>good (Or.inl ⟨hs,h⟩))
  rw [childBoxCount hQ hr s hs] at low
  have near : MainInternalRationalGrid.slopeClose N e q Q r s≤m^2/sqrt (ShortDescent.angleBins N:ℝ) :=
    le_of_not_gt (fun h=>good (Or.inr h))
  exact localTail n e q deg elo ehi qlo qhi rough o A Q hQ r hr s hs low near

/-- On a common tape an arbitrary additional intrinsic failure is charged
at its actual marked mass. Grid failure and the observed-count failure
together cost a fixed multiple of D^(-6B) before any parent is inspected. -/
theorem withGrid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ:=printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let u:=originalSampler N large sp
    let f:=fieldForm A
    let Z:=MainOriginalFibreMoment.hits (e:=e) (q:=q) N θ A o.ask
    let μ:=fun Q r (s : ZMod q)=>finiteMean N.size (ShortScorePhysicalWidth.sigma N)
       (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) (Z Q r s)
    ∀intrinsic : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop,
    markedMean u (M N) f (fun Q r s xs=>if intrinsic Q r s xs ∨ MainMarkedGridException.bad N e q Q r s ∨
       μ Q r s/2 < |Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)-μ Q r s| then 1 else 0) ≤
      markedMean u (M N) f (fun Q r s xs=>if intrinsic Q r s xs then 1 else 0)+
        (3+2*MainMarkedGridException.constant)*(D N)^(-6*B N) := by
  filter_upwards [original rh grh ω ω0,MainMarkedGridException.original rh grh,
    IntegerInputScales.geometry,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1] with N tail grid geo B1
  intro n e q deg elo ehi pr qlo qhi rough θ o A large sp u f Z μ intrinsic
  letI : Fact q.Prime := ⟨pr⟩
  let g := fun Q r (s : ZMod q) (_ : List (Option ℤ)) =>
    if MainMarkedGridException.bad N e q Q r s then (1:ℝ) else 0
  let h := fun Q r (s : ZMod q) (xs : List (Option ℤ)) =>
    if μ Q r s/2 < |Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)-μ Q r s| then (1:ℝ) else 0
  let i := fun Q r (s : ZMod q) (xs : List (Option ℤ)) => if intrinsic Q r s xs then (1:ℝ) else 0
  have price := (tail n e q deg elo ehi pr qlo qhi rough o A large sp).1
  change markedMean u (M N) f h≤_ at price
  have cost := grid n e q deg elo ehi qlo qhi large sp f
  change markedMean u (M N) f g≤_ at cost
  have ck : 0≤MainMarkedGridException.constant := by norm_num [MainMarkedGridException.constant]
  have dw := rpow_le_rpow_of_exponent_le geo.1 (show (-8:ℝ)*B N≤-6*B N by linarith only [B1])
  have bound := cost.trans (mul_le_mul_of_nonneg_left dw ck)
  apply le_trans (b:=markedMean u (M N) f (fun Q r s xs=>i Q r s xs+(g Q r s xs+h Q r s xs)))
  · apply orderedOnMarks
    intro Q hQ r hr s xs mark
    dsimp only [i,g,h]
    split_ifs <;> simp_all only [or_true,true_or,or_false,false_or,not_true_eq_false] <;> norm_num
  · rw [addOnMarks,addOnMarks]
    exact add_le_add_right ((add_le_add bound price).trans_eq (by ring)) _

end MainObservedHalfTail
#print axioms MainObservedHalfTail.original

#print axioms MainObservedHalfTail.withGrid
