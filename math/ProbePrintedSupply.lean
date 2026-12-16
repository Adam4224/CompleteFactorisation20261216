module

public import ProbeExactLOTransfer
public import ProbePrintedArithmetic

@[expose] public section

/-! Astra 6.2. The printed window, actual finite prime ideals and the
accepted probe law, from the signed endpoint estimates and Stark gap. -/

noncomputable section
namespace ProbePrintedSupply
open NumberField Finset Real IsDedekindDomain Polynomial SignedCertificates PublicFieldSquares
open ProbePrintedWindow ProbeCanonicalPopulation ProbeActualPrimeSums ProbeExactLOTransfer
open scoped NumberField Classical BigOperators

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
local notation "R" => (𝓞 K)
local notation "B" => (𝓞 L)
local notation "d" => Module.finrank ℚ K

private theorem logarithmic_band {T : ℕ} (hT : 10 ≤ T) (P : PrimeWindow K (xNat T)) :
    log (ProbeEffectiveWindow.window T/2) ≤ log (idealNorm P.val) ∧
    log (idealNorm P.val) ≤ log (ProbeEffectiveWindow.window T) := by
  have lo := (Finset.mem_Ioc.mp P.property.2).1
  have hi := (Finset.mem_Ioc.mp P.property.2).2
  have pos : 0 < ProbeEffectiveWindow.window T := ProbeEffectiveWindow.window_pos T
  have A : ProbeEffectiveWindow.window T/2 ≤ (idealNorm P.val : ℝ) := by
    rw [← cast_half_xNat hT]
    exact_mod_cast lo.le
  have upper : (idealNorm P.val : ℝ) ≤ ProbeEffectiveWindow.window T := by
    rw [← cast_xNat]
    exact_mod_cast hi
  exact ⟨log_le_log (by positivity) A, log_le_log (lt_of_lt_of_le (by positivity) A) upper⟩

private theorem logtwo_le_one : log (2 : ℝ) ≤ 1 :=
  (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))).trans (by norm_num)

theorem printed_sampler {f : ℤ[X]} (b : R) (A : ℤ)
    (bgen : Algebra.adjoin ℚ {algebraMap R K b} = ⊤)
    (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (nb H Delta D Vnorm T : ℕ)
    (printed : T = precision nb d H Delta D (ProbeGlobalDiscriminant.orderDiscriminant b).natAbs Vnorm)
    (Apos : A ≠ 0) (Abound : A.natAbs ≤ Vnorm) (Dpos : 0 < D)
    (u : Kˣ) (τ : L) (τsq : τ^2 = algebraMap K L (u : K))
    (τgen : Algebra.adjoin K {τ} = ⊤) (nontriv : (QuotientGroup.mk u : SquareClass K) ≠ 1)
    (support : (QuotientGroup.mk u : SquareClass K) ∈ @selmerGroup R _ _ K _ _ _
      (ProbeMinkowskiAllowance.support (K := K) D) 2)
    (roots : ℕ → List (Probe f))
    (complete : ∀ q : Probe f, q.p ∈ Ioc (xNat T/2) (xNat T) → q ∈ roots q.p)
    (bound : ∀ p, (roots p).length ≤ d) (unique : ∀ p, (roots p).Nodup)
    (labels : ∀ p q, q ∈ roots p → q.p = p)
    {c : ℝ} (hc : 0 < c) (wide : ProbeEffectiveWindow.threshold c 2 ≤ T)
    (β : Option ProbeExceptionalMass.Zero) (zero : RelativeZero)
    (Stark : ∀ b : ProbeExceptionalMass.Zero, β = some b → 1/(4*(Nat.factorial d : ℝ)*(T : ℝ)) ≤ 1-(b : ℝ))
    (LO : EndpointErrors (K := K) (L := L) c T β zero) :
    let x := xNat T
    let ok := ProbeSamplerWeights.acceptedTrials x d roots
    let S := (ok.image (ProbePopulation.proposal roots)).filter (fun z : Option (Probe f) => z.isSome)
    (∃ q : Probe f, some q ∈ S ∧ ProbeClassTest.Hits b A q (QuotientGroup.mk u) ∧
      ((ProbePopulation.trials x d).filter (fun z => ProbePopulation.proposal roots z = some q)).card = 1) ∧
    3 * (ok.filter (fun z => ∀ q : Probe f, ProbePopulation.proposal roots z = some q →
      ¬ ProbeClassTest.Hits b A q (QuotientGroup.mk u))).card ≤ 2 * ok.card ∧
    15/(32*(d : ℝ)*(Nat.factorial d : ℝ)*(T : ℝ)^8) ≤
      (ok.card : ℝ)/(ProbePopulation.trials x d).card := by
  let x := xNat T
  let X := ProbeEffectiveWindow.window T
  let l := log (X/2)
  let h := log X
  let M := X/2 - ProbeExceptionalMass.mass β X
  let E := error c d T
  let ok := ProbeSamplerWeights.acceptedTrials x d roots
  let G := (ProbeGlobalDiscriminant.orderDiscriminant b).natAbs
  have pg := precision_ge nb d H Delta D G Vnorm
  change T = precision nb d H Delta D G Vnorm at printed
  rw [← printed] at pg
  obtain ⟨hT, _, dT, _, _, Db, Gb, Vb⟩ := pg
  let all := primeIdeals K x
  let inert := inertPrimes K L x
  let supp := ProbeMinkowskiAllowance.support (K := K) D
  have dpos : 0 < d := Module.finrank_pos
  have xp : 0 < X := ProbeEffectiveWindow.window_pos T
  have sLb := ProbeEffectiveWindow.log_half_window_lower T hT
  have lp : 0 < l := lt_of_lt_of_le (by positivity : (0 : ℝ) < (T : ℝ)^8/4) sLb
  have span : h ≤ 9*l/8 := by
    apply QuadraticProbeMass.dyadic (by positivity)
    have t : (10 : ℝ) ≤ T := by exact_mod_cast hT
    have p : (32 : ℝ) ≤ (T : ℝ)^8 := (by norm_num : (32 : ℝ) ≤ (10 : ℝ)^8).trans
      (pow_le_pow_left₀ (by norm_num) t _)
    linarith only [logtwo_le_one, sLb, p]
  have hp : 0 < h := by linarith only [lp, (show l ≤ h by exact log_le_log (by positivity) (by linarith))]
  have unitA (p : ℕ) (pwin : p ∈ Ioc (x/2) x) (_ : p.Prime) : (A : ZMod p) ≠ 0 :=
    ProbePrintedArithmetic.int_unit_of_lt Apos
      (Abound.trans_lt ((smaller_than_window hT Vb).trans (mem_Ioc.mp pwin).1))
  have Gpos : ProbeGlobalDiscriminant.orderDiscriminant b ≠ 0 :=
    ProbePolynomialDiscriminant.order_discr_nonzero b bgen
  have simple (q : Probe f) (qwin : q.p ∈ Ioc (x/2) x) : aeval q.r (derivative f) ≠ 0 := by
    letI : Fact q.p.Prime := ⟨q.prime⟩
    exact ProbePrintedArithmetic.simple_public b A q.r bgen scaled (unitA _ qwin q.prime) q.root
      (ProbePrintedArithmetic.int_unit_of_lt Gpos ((smaller_than_window hT Gb).trans (mem_Ioc.mp qwin).1))
  let e := embedding bgen scaled unitA simple
  let population := all.map e
  have ePop := exact_population bgen scaled unitA simple roots complete
  obtain ⟨mainLower, small, totalErr, inertLower⟩ := window_counts hc hT wide dT β zero Stark LO
  change X/(4*(Nat.factorial d : ℝ)) ≤ M at mainLower
  change E ≤ M/16 at small
  change |(∑ p ∈ all, log (idealNorm p.val))-M| ≤ E at totalErr
  change M/2-E ≤ ∑ p ∈ inert, log (idealNorm p.val) at inertLower
  have totalUpper := (abs_le.mp totalErr).2
  have totalLower := (abs_le.mp totalErr).1
  have massPos : 0 < M := (by positivity : 0 < X/(4*(Nat.factorial d : ℝ))).trans_le mainLower
  have sub : inert ⊆ all := Finset.filter_subset _ _
  have weighted (q : Probe f) (hq : q ∈ population) : l ≤ log q.p ∧ log q.p ≤ h := by
    obtain ⟨P,_,rfl⟩ := Finset.mem_map.mp hq
    exact logarithmic_band hT P
  have actual (P : PrimeWindow K x) (hP : P ∈ inert) : ProbeClassTest.Hits b A (e P) (QuotientGroup.mk u) := by
    let q := e P
    letI : Fact q.p.Prime := ⟨q.prime⟩
    let Q := data P
    letI : Fact Q.p.Prime := ⟨Q.prime⟩
    have outside : Q.P ∉ supp := ProbePrintedArithmetic.outside_support Dpos P
      ((smaller_than_window hT Db).trans (mem_Ioc.mp P.property.2).1)
    have prime : (Ideal.map (algebraMap R B) Q.P.asIdeal).IsPrime := (Finset.mem_filter.mp hP).2
    have odd : q.p ≠ 2 := by
      have lo := (Finset.mem_Ioc.mp P.property.2).1
      change xNat T / 2 < q.p at lo
      have hb : ProbeClassAllowance.bits (2*2) ≤ T := (by decide : ProbeClassAllowance.bits (2*2) ≤ 10).trans hT
      exact ((smaller_than_window hT hb).trans lo).ne'
    let φ := ProbePrimeIdealWitness.reduction Q.P Q.residue
    have ker : RingHom.ker φ = Q.P.asIdeal := ProbePrimeIdealWitness.reduction_ker Q.P Q.residue
    have same : ProbeDegreeOne.primeOfReduction φ = Q.P := HeightOneSpectrum.ext ker
    have slope : φ b = (A : ZMod q.p) * q.r := by
      change φ b = (A : ZMod Q.p) * (φ b / (A : ZMod Q.p))
      have hn : (A : ZMod Q.p) ≠ 0 := unitA _ P.property.2 P.property.1
      rw [mul_comm (A : ZMod Q.p), div_mul_cancel₀ _ hn]
    exact QuadraticProbeExtension.hits_of_inert b A q φ slope u τ τsq τgen supp support nontriv odd
      (fun h => outside (same ▸ h)) (ker.symm ▸ prime)
  have hitSet : ∀ q ∈ inert.map e, ProbeClassTest.Hits b A q (QuotientGroup.mk u) := by
    intro q hq
    obtain ⟨P,hP,rfl⟩ := Finset.mem_map.mp hq
    exact actual P hP
  have upper' : ∑ q ∈ population, log q.p ≤ M+E := by
    rw [Finset.sum_map]
    change (∑ P ∈ all, log (idealNorm P.val)) ≤ M+E
    linarith only [totalUpper]
  have lower' : M/2-E ≤ ∑ q ∈ inert.map e, log q.p := by
    rw [Finset.sum_map]
    exact inertLower
  have density := ProbePopulation.hit_density_of_log_mass b A (QuotientGroup.mk u) population (inert.map e)
    (fun q => log q.p) (Finset.map_subset_map.mpr sub) hitSet lp weighted span small upper' lower'
  have mass : (15*X)/(64*(Nat.factorial d : ℝ)) ≤ (all.card : ℝ)*h := by
    have ls : ∑ P ∈ all, log (idealNorm P.val) ≤ (all.card : ℝ)*h := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (fun q (_ : q ∈ all) => (logarithmic_band hT q).2)
    have combine : (15/16)*M ≤ (all.card : ℝ)*h := by linarith only [small, totalLower, ls]
    have hb := mul_le_mul_of_nonneg_left mainLower (by norm_num : (0 : ℝ) ≤ 15/16)
    convert hb.trans combine using 1
    ring
  have countLower : (15*X)/(64*(Nat.factorial d : ℝ)*h) ≤ (all.card : ℝ) := by
    simpa only [div_div] using (div_le_iff₀ hp).mpr mass
  have totalCount := ProbeSamplerWeights.accepted_counts population roots ePop bound unique labels
  rw [Finset.card_map] at totalCount
  have denom : ((x-x/2)*d : ℕ) = (x/2)*d := by
    have hx := Nat.mul_div_cancel' (two_dvd_xNat hT)
    have two : x-x/2 = x/2 := by omega
    rw [two]
  let missP := population.filter (fun q => ¬ ProbeClassTest.Hits b A q (QuotientGroup.mk u))
  let missT := ok.filter (fun z => ∀ q : Probe f, ProbePopulation.proposal roots z = some q →
    ¬ ProbeClassTest.Hits b A q (QuotientGroup.mk u))
  have image : missT.image (ProbePopulation.proposal roots) = missP.image some := by
    ext v
    constructor
    · intro hv
      obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hv
      obtain ⟨hz,fail⟩ := Finset.mem_filter.mp hz
      obtain ⟨trial,some⟩ := Finset.mem_filter.mp hz
      rw [eq] at some
      cases v with
      | none => simp at some
      | some q =>
        have inPop := (ePop q).mpr (ProbeSamplerWeights.proposal_sound roots labels trial eq)
        exact mem_image.mpr ⟨q, mem_filter.mpr ⟨inPop, fail q eq⟩, rfl⟩
    · intro hv
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hq, fail⟩ := Finset.mem_filter.mp hq
      obtain ⟨band, listed⟩ := (ePop q).mp hq
      obtain ⟨z,hz,eq⟩ := ProbePopulation.trial_of_probe roots bound q band listed
      refine mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨hz, by rw [eq]; rfl⟩, ?_⟩, eq⟩
      intro q' eq'
      have equal : q' = q := Option.some.inj (eq'.symm.trans eq)
      simpa only [equal] using fail
  have inj : Set.InjOn (ProbePopulation.proposal roots) (↑missT : Set (ℕ × Fin d)) := by
    intro z hz t _ eq
    have hz' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1).2
    cases run : ProbePopulation.proposal roots z with
    | none => simp [run] at hz'
    | some q => exact ProbePopulation.proposal_unique roots unique labels run (eq.symm.trans run)
  have failCount := congrArg Finset.card image
  rw [card_image_of_injOn inj, card_image_of_injective _ (Option.some_injective _)] at failCount
  have nempty : inert.Nonempty := by
    have sm : M/16 < M/2 := div_lt_div_of_pos_left massPos (by norm_num) (by norm_num)
    have positive : 0 < M/2-E := sub_pos.mpr (small.trans_lt sm)
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at inertLower
    exact (not_le.mpr positive) inertLower
  obtain ⟨P,hP⟩ := nempty
  have yes := actual P hP
  have hPop : e P ∈ population := mem_map.mpr ⟨P, sub hP, rfl⟩
  obtain ⟨win, listed⟩ := (ePop _).mp hPop
  obtain ⟨z,hz,eq⟩ := ProbePopulation.trial_of_probe roots bound (e P) win listed
  refine ⟨⟨e P, mem_filter.mpr ⟨mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, by rw [eq]; rfl⟩, eq⟩, rfl⟩,
    yes, ProbePopulation.eligible_mass roots bound unique labels (e P) win listed⟩, ?_, ?_⟩
  · change 3 * missT.card ≤ 2 * ok.card
    rw [failCount, totalCount]
    simpa only [population, Finset.card_map] using density
  · change _ ≤ (ok.card : ℝ)/(ProbePopulation.trials x d).card
    rw [totalCount, ProbePopulation.trial_count, denom, Nat.cast_mul, cast_half_xNat hT]
    calc
      _ ≤ 15/(32*(d : ℝ)*(Nat.factorial d : ℝ)*h) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have boundlog : h ≤ (T : ℝ)^8 := by
          dsimp [h, X]
          rw [ProbeEffectiveWindow.log_window]
          exact mul_le_of_le_one_right (by positivity) logtwo_le_one
        gcongr
      _ = ((15*X)/(64*(Nat.factorial d : ℝ)*h))/(X/2*(d : ℝ)) := by
        field_simp [xp.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_right countLower (by positivity)

end ProbePrintedSupply

#print axioms ProbePrintedSupply.printed_sampler
