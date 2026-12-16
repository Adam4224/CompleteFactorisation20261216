module

public import MainGlobalCountMoment
public import MainSufficientCountMoment
public import MainExceptionalCountMoment
public import MainWeightedGlobalMean
public import OriginalMainProxyMoment

@[expose] public section

/-! Astra 6.2. On the true normalized original root-marked law, the realized
and global normalizations of the observed count both have bounded second
moment. The constant is uniform over the input, root prime and internal
main step for each fixed ordinary or bounded-ratio weighted mode family. -/
noncomputable section
namespace MainPrintedCountMoments
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

private theorem normalize {T mass mean Z₂ k c : ℝ} (tp : 0<T) (kp : 0<k)
    (mp : (1:ℝ)/8≤mass) (cp : 0≤c) (mom : Z₂≤c*T^2) (low : k*T≤mean) :
    (Z₂/mass)/mean^2≤8*c/k^2 := by
  have massp : 0<mass := lt_of_lt_of_le (by norm_num) mp
  have meanp : 0<mean := (mul_pos kp tp).trans_le low
  have sq := pow_le_pow_left₀ (mul_pos kp tp).le low 2
  rw [mul_pow] at sq
  have a := mul_le_mul_of_nonneg_left sq cp
  have b := mul_le_mul_of_nonneg_left mp (mul_nonneg cp (sq_nonneg mean))
  apply (div_le_div_iff₀ (sq_pos_of_pos meanp) (sq_pos_of_pos kp)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ massp).mpr
  calc
    Z₂*k^2 ≤ (c*T^2)*k^2 := mul_le_mul_of_nonneg_right mom (sq_nonneg _)
    _ = c*(k^2*T^2) := by ring
    _ ≤ c*mean^2 := a
    _ ≤ 8*c*mean^2*mass := by linarith only [b]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N<q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let u := originalSampler N large sp
    let f := fieldForm A
    let Z := MainOriginalFibreMoment.hits (e:=e) (q:=q) N θ A o.ask
    let μ := fun Q r (s : ZMod q) => finiteMean N.size (ShortScorePhysicalWidth.sigma N)
      (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) (Z Q r s)
    let obs := fun Q r s xs => Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)
    let m₀ := markedMean u (M N) f (fun _ _ (_ : ZMod q) _ => 1)
    let μ₀ := markedMean u (M N) f obs / m₀
    let α := OriginalMainScalarObservation.scalarConstant (1/512)
    let C := AuxiliaryOuterBand.factor ω
    (markedMean u (M N) f (fun Q r s xs => (obs Q r s xs)^2)/m₀)/μ₀^2 ≤
      8*8584/(α/(48*C))^2 ∧
    markedMean u (M N) f (fun Q r s xs => (obs Q r s xs)^2/(μ Q r s)^2)/m₀ ≤
      8*((2*C/α)^2*8584+C/α) := by
  filter_upwards [OriginalMainProxyMoment.point rh ω ω0, MainInternalMarked.original rh grh,
    OriginalMainCountAtPrintedStep.original rh grh ω ω0, printedStep, OriginalMainNearTape.transfer,
    MainInternalRational.baseTop.eventually_ge_atTop 3, MainSufficientCountMoment.original rh grh ω ω0,
    MainExceptionalCountMoment.original rh grh ω ω0, MainWeightedGlobalMean.original rh grh ω ω0,
    IntegerInputScales.geometry,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with
    N point rat signed steps tape base3 sufficient exceptional glob geom H0
  intro n e q deg elo ehi pr qlo qhi rough θ o A large sp u f Z μ obs m₀ μ₀ α C
  letI : Fact q.Prime := ⟨pr⟩
  let V := internalWidth N e
  let T := childReference q (y N) (M N) V * envelope N q V o.ask
  let bad := deficient q (y N) (M N) V
  let W := fun Q r s xs => (obs Q r s xs)^2/(μ Q r s)^2
  let Z₂ := markedMean u (M N) f (fun Q r s xs => (obs Q r s xs)^2)
  have ap : 0<α := div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num)
  have cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have q2 : 2<q := (by decide : 2<3).trans_le (base3.trans qlo.le)
  have st := steps e elo ehi
  have sc := signed n e q deg elo ehi pr qlo.le qhi rough o A large sp
  have tp : 0<T := (exp_pos _).trans_le sc.2.1
  have bound := MainGlobalCountMoment.onOriginal θ A o.ask large sp (q:=q) (by
    intro Q hQ r hr s hs
    have low := (tape n q Q r deg q2 (qhi.trans (Nat.pow_le_pow_right (by decide) ehi))
      (f Q r) s hs (fun _=>0) (by simp)).1
    refine ⟨(div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr pr.pos))).trans_le low,?_⟩
    intro v hv
    exact point n e q (y N) Q r deg elo ehi q2 qhi θ st.1 st.2.1 st.2.2.1 hQ hr (f Q r) s hs v hv o)
    (rat e q elo ehi pr qlo qhi large sp n f) sc.2.2
  have B0 : 0≤B N := by unfold B; positivity
  have pow1 := rpow_le_one_of_one_le_of_nonpos geom.1 (show -7*B N≤0 by linarith only [B0])
  have zbound : Z₂≤8584*T^2 := bound.trans (mul_le_mul_of_nonneg_right
    (by linarith only [pow1]) (sq_nonneg _))
  obtain ⟨mass,_,low⟩ := glob n e q deg elo ehi pr qlo.le qhi rough o A large sp
  refine ⟨normalize tp (div_pos ap (mul_pos (by norm_num) cp)) mass (by norm_num) zbound
    (by convert low using 1; ring),?_⟩
  have good := sufficient n e q deg elo ehi pr qlo.le qhi rough o A large sp
  have exc := exceptional n e q deg elo ehi pr qlo.le qhi rough o A large sp
  let a := fun Q r s xs => if bad Q r s then W Q r s xs else 0
  let b := fun Q r s xs => if bad Q r s then 0 else W Q r s xs
  have split : markedMean u (M N) f W=markedMean u (M N) f a+markedMean u (M N) f b := by
    rw [←addOnMarks]
    congr 1
    funext Q r s xs
    by_cases h : bad Q r s <;> simp [a,b,h]
  have gb : markedMean u (M N) f b≤(2*C/α)^2*8584 := calc
    _ ≤ ((2*C/α)^2/T^2)*Z₂ := good
    _ ≤ ((2*C/α)^2/T^2)*(8584*T^2) := mul_le_mul_of_nonneg_left zbound (by positivity)
    _ = _ := by field_simp [tp.ne',ap.ne']
  have eb : markedMean u (M N) f a≤C/α := exc.trans (mul_le_of_le_one_right
    (div_nonneg cp.le ap.le) (exp_le_one_iff.mpr (by linarith only [H0])))
  change markedMean u (M N) f W/m₀≤_
  rw [split]
  apply (div_le_iff₀ (show 0<m₀ from lt_of_lt_of_le (by norm_num) mass)).mpr
  have nneg : 0≤(2*C/α)^2*8584+C/α := add_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg cp.le ap.le)
  calc
    _ ≤ (2*C/α)^2*8584+C/α := (add_le_add eb gb).trans_eq (add_comm _ _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left mass nneg]

end MainPrintedCountMoments
#print axioms MainPrintedCountMoments.original
