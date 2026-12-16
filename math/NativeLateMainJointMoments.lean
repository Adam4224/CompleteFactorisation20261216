module

public import NativeLateMainPrimeBias

@[expose] public section

/-! Astra 6.2. Both printed moments of M/(Q-1) on the same finite
late-main field and root, before and after actual setup. -/
noncomputable section
namespace NativeLateMainJointMoments

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainIncoming NativeLateMainRootTape NativeLateMainJointLaw
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (fieldHeight fieldAndWidthTop timeTop)
open NativeWeightedPooledCentre (primeBias)
open SamplingPrimeThetaMoment (value)
open PhysicalJointPrimeMoments (first second)
open MainPrivateGenusLimit (Rough)
open FiniteExpectation OriginalFieldLaw
open scoped Classical BigOperators Topology
set_option maxRecDepth 21000
set_option maxHeartbeats 8000000

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

private theorem compare {d X Y Z : ℝ} (d0 : 0≤d) (dh : d≤1/2)
    (mass : |X-1|≤d) (num : |Y-Z|≤4*d) (z0 : 0≤Z) (z4 : Z≤4) : |Y/X-Z|≤16*d := by
  have xl : 1/2≤X := by linarith only [(abs_le.mp mass).1,dh]
  have xp : 0<X := (by norm_num : (0:ℝ)<1/2).trans_le xl
  rw [show Y/X-Z=((Y-Z)-Z*(X-1))/X by field_simp [xp.ne'];ring,
    abs_div,abs_of_pos xp]
  apply (div_le_iff₀ xp).mpr
  have v := abs_sub (Y-Z) (Z*(X-1))
  rw [abs_mul,abs_of_nonneg z0] at v
  have w := mul_le_mul z4 mass (abs_nonneg _) (by norm_num : (0:ℝ)≤4)
  have s := mul_le_mul_of_nonneg_left xl (show 0≤16*d by positivity)
  linarith only [v,w,s,num]

theorem both {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
      ∀n,n+2=mainDegree N → ∀q : Incoming k N,
      ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂)
        (large : 64≤N.size) (env : 0<envSize (M N)),
      let P := law k N (M N) (n+2) large env
      let R := PhysicalRootedLaw.mark (q:=q.val) base.form
      let A := accepted (N:=N) base.form
      let mass := PhysicalRootedLaw.count P R (fun _=>1)
      let b := fun z : Tape×ZMod q.val=>primeBias (M N) z.1.1.1
      0<mass ∧ ∀mp : 0<mass,
        let J := PhysicalRootedLaw.rooted P R mp
        let K := conditioned J (fun z=>A z.1)
        1/2≤J.prob (fun z=>A z.1) ∧ (∀z∈J.support,|b z|≤2) ∧
        |J.mean b-first|≤ε ∧ |J.mean (fun z=>(b z)^2)-second|≤ε ∧
        |K.mean b-first|≤ε ∧ |K.mean (fun z=>(b z)^2)-second|≤ε := by
  obtain ⟨one,two⟩ := SamplingPrimeMoments.actual rh
  have exp0 : Tendsto (fun N=>exp (-H N)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)
  filter_upwards [NativeLateMainPrimeBias.tiltFlat late,massBounds late rh,
    Metric.tendsto_nhds.mp (one.comp fieldAndWidthTop.1) (ε/4) (by positivity),
    Metric.tendsto_nhds.mp (two.comp fieldAndWidthTop.1) (ε/4) (by positivity),
    fieldAndWidthTop.1.eventually_ge_atTop 2000,
    exp0.eventually (gt_mem_nhds (show 0<min (1/2:ℝ) (ε/800) from lt_min (by norm_num) (by positivity)))]
    with N flat native one two big error
  intro nz odd rough n deg q B₂ base large env P R A mass b
  change 2000≤M N at big
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let f := base.form
  let δ := exp (-H N)
  have δ0 : 0≤δ := (exp_pos _).le
  obtain ⟨δh,δε⟩ := lt_min_iff.mp error
  obtain ⟨ml,_,accepts⟩ := native odd rough n deg q base large env
  have mp := (by norm_num : (0:ℝ)<1/8).trans_le ml
  refine ⟨mp,?_⟩
  intro mp J K
  obtain ⟨half,loss⟩ := accepts mp
  have charge : 1-J.prob (fun z=>A z.1)≤48*δ := loss
  have goodQ (z : Tape×ZMod q.val) (hz : z∈J.support) : z.1.1.1∈fieldPrimes (M N) := by
    exact (mem_product.mp (mem_sigma.mp (mem_product.mp hz).1).1).1
  have range (z : Tape×ZMod q.val) (hz : z∈J.support) : 0≤b z ∧ b z≤2 := by
    have h := PhysicalSourceRationalCentre.bounds big (goodQ z hz)
    have pr := (fieldPrimeData (goodQ z hz)).1
    dsimp only [b,primeBias]
    rw [Nat.totient_prime pr]
    exact ⟨zero_le_one.trans h.1,h.2.trans (by norm_num)⟩
  have same (z : Tape×ZMod q.val) (hz : z∈J.support) : b z=value (M N) z.1.1.1 := by
    have pr := (fieldPrimeData (goodQ z hz)).1
    unfold value
    dsimp only [b,primeBias]
    rw [Nat.totient_prime pr,Nat.cast_sub (Nat.one_le_of_lt pr.pos),Nat.cast_one]
  let w := NativeLateMainPrimeBias.tilt (k:=k) (N:=N) (q:=q.val) f
  have W : originalMean (M N) (fun Q r=>|w Q r-1|)≤δ := by
    have h := originalMono (M N) _ (fun _ _=>δ) (fun Q hQ r hr=>flat n deg q large f Q hQ r hr)
    exact h.trans_eq (FifthOwnRationalPopulation.meanConst (M N) env δ)
  have den := (SamplingPrimeL1.massError (M N) env w).trans W
  have calcAt (j : ℕ) (j2 : j≤2) :
      |J.mean (fun z=>(b z)^j)-originalMean (M N) (fun Q _=>(value (M N) Q)^j)|≤16*δ := by
    have same' := J.congr (fun z hz=>congrArg (fun x : ℝ=>x^j) (same z hz))
    rw [same',NativeLateMainPrimeBias.tiltedMean (k:=k) (q:=q.val) large env f (fun Q _=>(value (M N) Q)^j) mp]
    have num := (SamplingPrimeL1.error (M N) j (by omega : 8≤M N) j2 w).trans
      (mul_le_mul_of_nonneg_left W (by norm_num))
    have pt (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) := (SamplingPrimeMoments.weightBounds (M N) Q j j2
      (by omega : 8≤M N) hQ).2.2
    have low : 0≤originalMean (M N) (fun Q _=>(value (M N) Q)^j) := by
      rw [←FifthOwnRationalPopulation.meanConst (M N) env 0]
      exact originalMono _ _ _ (fun Q hQ _ _=>(pt Q hQ).1)
    have upper : originalMean (M N) (fun Q _=>(value (M N) Q)^j)≤4 := by
      rw [←FifthOwnRationalPopulation.meanConst (M N) env 4]
      exact originalMono _ _ _ (fun Q hQ _ _=>(pt Q hQ).2)
    exact compare δ0 δh.le den num low upper
  have o1 := calcAt 1 (by decide)
  have o2 := calcAt 2 (by decide)
  simp only [pow_one] at o1
  have a : |J.mean b-first|≤16*δ+ε/4 := (abs_sub_le _ _ _).trans (add_le_add o1 one.le)
  have v : |J.mean (fun z=>(b z)^2)-second|≤16*δ+ε/4 := (abs_sub_le _ _ _).trans (add_le_add o2 two.le)
  have g₁ := PhysicalPrimeSetupTransfer.bounded J (fun z=>A z.1) b 2 range half
  have g₂ := PhysicalPrimeSetupTransfer.bounded J (fun z=>A z.1) (fun z=>(b z)^2) 4
    (fun z hz=>⟨sq_nonneg _,(pow_le_pow_left₀ (range z hz).1 (range z hz).2 2).trans_eq (by norm_num)⟩) half
  refine ⟨half,fun z hz=>by rw [abs_of_nonneg (range z hz).1];exact (range z hz).2,
    a.trans (by linarith only [δε,ep]),v.trans (by linarith only [δε,ep]),?_,?_⟩
  · exact (abs_sub_le (K.mean b) (J.mean b) _).trans ((add_le_add g₁ a).trans
      (by linarith only [charge,δε,ep]))
  · exact (abs_sub_le (K.mean (fun z=>(b z)^2)) (J.mean (fun z=>(b z)^2)) _).trans ((add_le_add g₂ v).trans
      (by linarith only [charge,δε,ep]))

end NativeLateMainJointMoments
