module

public import FifthChildSignedLaw
public import Mathlib.Data.Nat.Size
public import MainInternalRationalLaw
public import MainEnvelopeAtPoint

@[expose] public section

/-! Astra 6.2. Rational deficiency relative to the actual physical point
density in every printed internal main box, on the original finite tape. -/
noncomputable section
namespace MainExceptionalDensity

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization MainInternalRational MainInternalPhysicalEndpoint
open FifthOwnRationalPopulation (rootScale workScale workTop timeTop mainRanges)
open scoped Classical BigOperators Topology

set_option maxRecDepth 10000
set_option maxHeartbeats 2300000

def price (N e q : ℕ) : ℝ :=
  67584 * log (M N : ℝ) * ((productEnd (M N) (internalWidth N e)).size : ℝ) /
    childReference q (y N) (M N) (internalWidth N e)

def markedDeficiency (N e q n : ℕ) [NeZero q]
    (large : 64 ≤ N.size) (sp : 0 < ShortScorePhysicalWidth.sigma N)
    (f : ℕ → ℕ → FieldIncidences.Form (n+2)) : ℝ :=
  FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp) (M N) f
    (fun Q r s _ => if deficient q (y N) (M N) (internalWidth N e) Q r s then 1 else 0)

/-- Retain the reciprocal true rational reference instead of replacing the
finite failure price by its coarser exponential bound. -/
theorem rationalPrice (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (e q : ℕ) [Fact q.Prime],
      baseBits N ≤ e → e ≤ firstBits N → 2^baseBits N ≤ q → q ≤ 2^e →
      badProbability q (y N) (M N) (internalWidth N e) ≤ price N e q := by
  obtain ⟨C, C0, deficiency⟩ := deficientProbability grh
  filter_upwards [MainInternalRationalLaw.allowances rh C0, MainInternalRationalLaw.guards,
    MainInternalRational.referenceFloor rh, FifthIncomingPooledBudget.parentDenominatorLower rh,
    FifthOwnRationalPopulation.primeMargins, timeTop.eventually_ge_atTop 1]
    with N allowances guards floor many primes H1
  intro e q inst elo ehi qlo qhi
  let V := internalWidth N e
  obtain ⟨yM, VM, qM, product⟩ := guards e q ehi qhi
  have M32 := many.1
  have positive := (exp_pos _).trans_le (floor e q elo ehi inst.out qlo qhi)
  have J : log (1:ℝ) ≤ H N/1000 := by rw [log_one]; linarith only [H1]
  have allow := allowances e q elo ehi inst.out qlo qhi 1 zero_lt_one J
  simp only [one_pow, mul_one] at allow
  have raw := deficiency q (y N) (M N) V ((by decide : 0 < 32).trans_le M32)
    yM VM qM many.2.2.1 positive allow
  exact raw.trans (FifthChildRationalPopulation.finiteFailureBound rh M32 inst.out.pos
    positive primes.2.1 product)

private theorem rootIndicator {N n q Q r : ℕ} (large : 64 ≤ N.size)
    (sp : 0 < ShortScorePhysicalWidth.sigma N)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (hs : admissible q Q r s) :
    SamplerTransfer.vector (FifthIncomingPublic.originalSampler N large sp).mean (n+2)
        (fun xs => if FifthIncomingPublic.marked Q r f s xs then 1 else 0) =
      OriginalSignedRootTape.finiteMass N.size (ShortScorePhysicalWidth.sigma N)
        (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) := by
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let u := FifthIncomingPublic.originalSampler N large sp
  have congrVector (k : ℕ) (a b : List (Option ℤ) → ℝ)
      (agree : ∀ xs, xs.length=k → a xs=b xs) :
      SamplerTransfer.vector u.mean k a=SamplerTransfer.vector u.mean k b := by
    induction k generalizing a b with
    | zero => exact agree [] rfl
    | succ k ih =>
      change u.mean (fun z => SamplerTransfer.vector u.mean k (fun xs => a (z::xs))) =
        u.mean (fun z => SamplerTransfer.vector u.mean k (fun xs => b (z::xs)))
      congr 1
      funext z
      exact ih _ _ (fun xs length => agree (z::xs) (by simp [length]))
  have eq : SamplerTransfer.vector u.mean (n+2)
        (fun xs => if FifthIncomingPublic.marked Q r f s xs then 1 else 0) =
      SamplerTransfer.vector u.mean (n+2)
        (FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id E)
          (PhysicalFiniteSampler.read id (fun _ : Fin (n+2) → ℤ => (1:ℝ)))) := by
    apply congrVector
    intro xs len
    have complete : none∉xs ↔ xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
      constructor
      · intro good
        apply List.ext_getElem?' (fun i hi => ?_)
        simp only [VectorCoefficientLaw.listed, List.length_ofFn, len, max_self] at hi
        let j : Fin xs.length := ⟨i,len.symm ▸ hi⟩
        have present : xs.get j≠none := fun missing => good (List.mem_iff_get.mpr ⟨j,missing⟩)
        cases hj : xs.get j with
        | none => exact (present hj).elim
        | some value =>
          have get : xs[i]?=some (some value) :=
            (show xs[j.val]? = some (xs.get j) from List.getElem?_eq_getElem j.isLt).trans (congrArg some hj)
          simp only [VectorCoefficientLaw.listed, List.getElem?_ofFn, dif_pos hi,
            PhysicalFiniteSampler.decode, get, Option.join, Option.getD, Option.bind, id_eq] <;> rfl
      · intro listed
        rw [listed]
        intro hit
        change none ∈ List.ofFn (fun i : Fin (n+2) => some (PhysicalFiniteSampler.decode (n+2) xs i)) at hit
        obtain ⟨i,hi⟩ := List.mem_ofFn.mp hit
        exact Option.some_ne_none _ hi
    have support : FifthIncomingPublic.marked Q r f s xs ↔ PhysicalFiniteSampler.accepts id E xs := by
      unfold FifthIncomingPublic.marked PhysicalFiniteSampler.accepts
      rw [complete]
      simp only [hs, true_and, id_eq]
      constructor
      · rintro ⟨listed, hit⟩
        refine ⟨listed,?_⟩
        change FieldIncidences.isRoot (sampledForm Q r f
          (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))) q s.val
        rwa [←listed]
      · rintro ⟨listed, hit⟩
        change FieldIncidences.isRoot (sampledForm Q r f
          (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))) q s.val at hit
        exact ⟨listed,by rwa [←listed] at hit⟩
    simpa only [FiniteGaussianRoot.mask, PhysicalFiniteSampler.read, id_eq] using
      (if_congr support rfl rfl :
        (if FifthIncomingPublic.marked Q r f s xs then (1:ℝ) else 0) =
          if PhysicalFiniteSampler.accepts id E xs then 1 else 0)
  rw [eq, FifthIncomingPublic.originalSamplerTape, FifthChildSignedLaw.masked]
  rfl

/-- The original completed root event pays the actual likelihood once,
giving \(3\) times the prospective rational probability. -/
theorem originalMarked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (e q n : ℕ) [Fact q.Prime],
      baseBits N ≤ e → e ≤ firstBits N → 2^baseBits N ≤ q → q ≤ 2^e →
      n+2 = mainDegree N →
      ∀ (large : 64 ≤ N.size) (sp : 0 < ShortScorePhysicalWidth.sigma N)
        (f : ℕ → ℕ → FieldIncidences.Form (n+2)),
        markedDeficiency N e q n large sp f ≤ 3 * price N e q := by
  filter_upwards [rationalPrice rh grh, FirstInternalWeightedMesh.finiteRootTransfer,
    baseTop.eventually_ge_atTop 3, timeTop.eventually_ge_atTop 1, IntegerInputScales.geometry]
    with N rational transfer base H1 geo
  intro e q n inst elo ehi qlo qhi degree large sp f
  let V := internalWidth N e
  let u := FifthIncomingPublic.originalSampler N large sp
  let cap := (3:ℝ)/(q:ℝ)
  have q2 : 2 < q := (by decide : 2 < 3).trans_le (base.trans qlo)
  have qY : q ≤ childY N := qhi.trans (Nat.pow_le_pow_right (by decide) ehi)
  have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr inst.out.pos
  have d : exp (-(1538*H N)) ≤ 1 := by
    rw [←exp_zero]
    exact exp_le_exp.mpr (by linarith only [H1])
  have bound (Q r : ℕ) (s : ZMod q) :
      SamplerTransfer.vector u.mean (n+2) (fun xs =>
        if FifthIncomingPublic.marked Q r (f Q r) s xs then
          (if deficient q (y N) (M N) V Q r s then 1 else 0) else 0) ≤
        cap * (if deficient q (y N) (M N) V Q r s then 1 else 0) := by
    by_cases hd : deficient q (y N) (M N) V Q r s
    · have step := transfer n q Q r degree q2 qY (f Q r) s hd.1 (fun _ => 0)
        1 1 0 (by norm_num) d d
      have zero : |FibreWeights.conditioned
          (CoefficientLaw.raw (k:=n+2) (ShortScorePhysicalWidth.sigma N:ℝ)) id
          (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) (fun _ => 0)| ≤
          1*1*(D N)^(-8*IntegerInputScales.B N+0) := by
        simp [FibreWeights.conditioned, rpow_nonneg (zero_le_one.trans geo.1)]
      simp only [if_pos hd, mul_one]
      rw [rootIndicator large sp (f Q r) s hd.1]
      exact (le_div_iff₀ q0).mpr (by simpa only [mul_comm] using (step zero).2.1)
    · simp only [if_neg hd, ite_self, mul_zero, FifthWindowCase.vectorConst, le_refl]
  have charge : markedDeficiency N e q n large sp f ≤ 3 * badProbability q (y N) (M N) V := by
    unfold markedDeficiency FifthIncomingPublic.markedMean
    simp_rw [vectorSum]
    apply (originalMono (M N) _ (fun Q r =>
      ∑s : ZMod q, cap * (if deficient q (y N) (M N) V Q r s then 1 else 0))
      (fun Q _ r _ => sum_le_sum (fun s _ => bound Q r s))).trans_eq
    simp_rw [←mul_sum, ←Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    change originalMean (M N) (fun Q r => cap * badCount q (y N) (M N) V Q r) = _
    rw [originalScale, badProbability]
    dsimp only [cap]
    ring
  exact charge.trans (mul_le_mul_of_nonneg_left (rational e q elo ehi qlo qhi) (by norm_num))

/-- The original marked mass also has an absolute bound on empty fibres
and needs no eligible witness at any rational environment. -/
theorem originalExponential (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (e q n : ℕ) [Fact q.Prime],
      baseBits N ≤ e → e ≤ firstBits N → 2^baseBits N ≤ q → q ≤ 2^e →
      n+2 = mainDegree N →
      ∀ (large : 64 ≤ N.size) (sp : 0 < ShortScorePhysicalWidth.sigma N)
        (f : ℕ → ℕ → FieldIncidences.Form (n+2)),
        markedDeficiency N e q n large sp f ≤ exp (-(969/1000:ℝ)*H N) := by
  have grow := (tendsto_exp_mul_div_rpow_atTop 4 (1/1000) (by norm_num : (0:ℝ)<1/1000)).comp timeTop
  filter_upwards [originalMarked rh grh, MainInternalRational.referenceFloor rh,
    MainInternalRationalLaw.guards, FifthIncomingPooledBudget.parentDenominatorLower rh,
    mainRanges, workTop.eventually_ge_atTop 2, IntegerInputScales.geometry,
    grow.eventually_ge_atTop 2000000]
    with N marked mFloor guards many main W2 geo growth
  intro e q n inst elo ehi qlo qhi degree large sp f
  let V := internalWidth N e
  let T := productEnd (M N) V
  let m := childReference q (y N) (M N) V
  have mlo : exp ((97/100:ℝ)*H N) ≤ m := mFloor e q elo ehi inst.out qlo qhi
  have Mp := (by decide : 0<32).trans_le many.1
  have TL := (guards e q ehi qhi).2.2.2
  have size := (Nat.cast_le.mpr (Nat.size_le_size TL) : (T.size:ℝ) ≤ ((M N)^2).size).trans
    (logSize (Nat.pow_pos Mp : 0<(M N)^2))
  rw [Nat.cast_pow, log_pow] at size
  norm_num only [Nat.cast_ofNat] at size
  have hm := main.2.2.2.2.2.1
  have ts : (T.size:ℝ) ≤ 6 * workScale N := by linarith only [size,hm,W2]
  have wp : 0 < workScale N := (by norm_num : (0:ℝ)<2).trans_le W2
  have HH : 0 < H N := mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _)
    (zero_lt_one.trans_le geo.2.1)
  have aH : rootScale N ≤ H N := by
    change rootScale N ≤ rootScale N * lam N
    exact le_mul_of_one_le_right (rpow_nonneg (zero_le_one.trans geo.1) _) geo.2.1
  have wH : workScale N ≤ (H N)^2 := calc
    _ = rootScale N * H N := rfl
    _ ≤ H N * H N := mul_le_mul_of_nonneg_right aH HH.le
    _ = _ := (pow_two _).symm
  have prod := mul_le_mul hm ts (Nat.cast_nonneg T.size) (by positivity : 0 ≤ (5/4:ℝ)*workScale N)
  have w4 := pow_le_pow_left₀ wp.le wH 2
  have p :
      3*67584*log (M N:ℝ)*(T.size:ℝ) ≤ exp ((1/1000:ℝ)*H N) := by
    change (2000000:ℝ) ≤ exp ((1/1000:ℝ)*H N)/(H N)^(4:ℝ) at growth
    have top := (le_div_iff₀ (rpow_pos_of_pos HH _)).mp growth
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num, rpow_natCast] at top
    nlinarith only [prod,w4,top,sq_nonneg (workScale N)]
  refine (marked e q n elo ehi qlo qhi degree large sp f).trans ?_
  unfold price
  rw [←mul_div_assoc]
  refine (div_le_div₀ (by positivity : 0≤exp ((1/1000:ℝ)*H N)) ?_ (exp_pos _) mlo).trans_eq ?_
  · convert p using 1; ring
  · rw [←exp_sub, ←sub_mul, show (1/1000:ℝ)-(97/100:ℝ)=-(969/1000:ℝ) by norm_num]

/-- The original marked deficiency is exponentially small relative to the
reference of every actual eligible point, including points of deficient fibres. -/
theorem relative (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0 < ω) :
    ∀ᶠ N : ℕ in atTop, ∀ (e q n : ℕ) [Fact q.Prime] (θ : ℝ)
      (o : OriginalMainCalibration.Mode e (next N e θ) ω ω0),
      baseBits N ≤ e → e ≤ firstBits N → 2^baseBits N ≤ q → q ≤ 2^e →
      0 < θ → θ ≤ 69/20 → next N e θ ≤ e → n+2 = mainDegree N →
      ∀ (large : 64 ≤ N.size) (sp : 0 < ShortScorePhysicalWidth.sigma N)
        (f : ℕ → ℕ → FieldIncidences.Form (n+2)),
      ∀Q ∈ fieldPrimes (M N), ∀r ∈ offsets (M N), ∀s : ZMod q,
        ∀v ∈ childBox q (y N) (M N) (internalWidth N e) Q r s,
      markedDeficiency N e q n large sp f ≤
        exp (-(1/1000:ℝ)*H N) * OriginalMainLocalCount.density N q Q r o.ask v := by
  filter_upwards [originalExponential rh grh, OriginalMainCalibration.outerReference rh grh ω ω0,
    OriginalMainPhysicalVolume.integerSize] with N loss outer sizes
  intro e q n inst θ o elo ehi qlo qhi θ0 θcap step degree large sp f Q hQ r hr s v hv
  let V := internalWidth N e
  have vv : FifthChildAlgebra.PointData q (y N) (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) V Q r s hQ hr v hv
  let a := AuxiliaryEnvelopeAtPoint.site vv
  have vp : 0<V := (Nat.zero_le _).trans_lt (vv.below.trans_le (denominatorLe vv.denominator))
  have kV : 1≤2*V^2 := by
    have k : (1:ℕ)≤V^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ vp.ne')
    omega
  have hN := (sizes e a.h 1 θ elo ehi θ0 θcap step a.pos a.high (by decide) kV).1
  have density : exp (-(968/1000:ℝ)*H N) ≤ OriginalMainLocalCount.density N q Q r o.ask v := by
    simpa only [OriginalMainLocalCount.density, FifthChildPairAtSearch.radius, a, AuxiliaryEnvelopeAtPoint.site]
      using (outer e q a.h a.b θ a.t o elo ehi θ0 θcap step inst.out.pos qhi
        a.pos a.high hN a.left a.right a.t0 a.t1).2.1
  calc
    _ ≤ exp (-(969/1000:ℝ)*H N) := loss e q n elo ehi qlo qhi degree large sp f
    _ = exp (-(1/1000:ℝ)*H N) * exp (-(968/1000:ℝ)*H N) := by
      rw [←exp_add, ←add_mul,
        show -(1/1000:ℝ)+ -(968/1000:ℝ)=-(969/1000:ℝ) by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_left density (exp_pos _).le

end MainExceptionalDensity
#print axioms MainExceptionalDensity.rationalPrice
#print axioms MainExceptionalDensity.originalMarked
#print axioms MainExceptionalDensity.originalExponential
#print axioms MainExceptionalDensity.relative
