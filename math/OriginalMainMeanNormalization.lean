module

public import OriginalMainCountAtPrintedStep

@[expose] public section

/-! Astra 6.2. Normalizing the true ordinary count on the original marked
main-field law. The only scalar hypothesis is a lower probability of smoothness
at each actual point of a rational-good fibre. -/
noncomputable section
namespace OriginalMainMeanNormalization

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open OriginalMainRootedResidual MainInternalRational MainInternalPhysicalEndpoint OriginalMainLocalCount OriginalSignedRootTape
open FifthChildRationalGrid
open scoped Classical BigOperators Topology

set_option maxRecDepth 10000
set_option maxHeartbeats 3400000

theorem allowedCount {q Q r : ℕ} [Fact q.Prime] (unit : (Q:ZMod q)≠0) :
    (∑s : ZMod q,if admissible q Q r s then (1:ℝ) else 0)=((q-1:ℕ):ℝ) := by
  let z := (Q:ZMod q)⁻¹*(r:ZMod q)
  have atRoot : (Q:ZMod q)*z=r := by
    rw [←mul_assoc,mul_inv_cancel₀ unit,one_mul]
  have root (s : ZMod q) : admissible q Q r s ↔ s≠z := by
    constructor
    · intro h eq
      exact h (atRoot ▸ congrArg (fun i : ZMod q => (Q:ZMod q)*i) eq.symm)
    · intro ne hz
      exact ne ((mul_right_inj' unit).mp (hz.symm.trans atRoot.symm))
  rw [←sum_filter]
  have cards : (univ : Finset (ZMod q)).filter (admissible q Q r)=univ.erase z := by
    ext s
    simp only [mem_filter,mem_univ,true_and,mem_erase,root,and_true]
  rw [cards]
  simp only [sum_const,card_erase_of_mem (mem_univ z),card_univ,ZMod.card,nsmul_eq_mul,mul_one]

theorem goodTags (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    letI : Fact q.Prime := ⟨pr⟩
    1/2≤markedMean q (M N) (fun Q r s => if deficient q (y N) (M N) (internalWidth N e) Q r s then 0 else 1) := by
  filter_upwards [MainInternalRationalLaw.original rh grh,MainInternalRationalLaw.guards,
    FifthIncomingPooledBudget.parentDenominatorLower rh,MainInternalRational.baseTop.eventually_ge_atTop 3,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 10] with N law guard many bottom late
  intro e q elo ehi pr qlo qU
  letI : Fact q.Prime := ⟨pr⟩
  let V := internalWidth N e
  let C := fun Q r (s : ZMod q) => if deficient q (y N) (M N) V Q r s then (1:ℝ) else 0
  let G := fun Q r (s : ZMod q) => if deficient q (y N) (M N) V Q r s then (0:ℝ) else 1
  let U := fun (_ _ : ℕ) (_ : ZMod q) => (1:ℝ)
  have q3 : 3≤q := bottom.trans qlo
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have env := many.2.2.1
  have Cexact : markedMean q (M N) C=badProbability q (y N) (M N) V := by
    unfold markedMean badProbability badCount
    congr 1
    apply le_antisymm
    all_goals
      apply originalMono
      intro Q _ r _
    all_goals
      have z : (∑s : ZMod q,if admissible q Q r s then C Q r s else 0)=
          (((univ : Finset (ZMod q)).filter (deficient q (y N) (M N) V Q r)).card:ℝ) := by
        dsimp only [C]
        simp_rw [show ∀s : ZMod q,(if admissible q Q r s then
            (if deficient q (y N) (M N) V Q r s then (1:ℝ) else 0) else 0)=
            if deficient q (y N) (M N) V Q r s then 1 else 0 by
          intro s
          by_cases h : admissible q Q r s
          · rw [if_pos h]
          · rw [if_neg h,if_neg (fun d => h d.1)]]
        rw [←sum_filter]
        simp only [sum_const,nsmul_eq_mul,mul_one]
      first | exact z.le | exact z.ge
  have Uexact : markedMean q (M N) U=((q-1:ℕ):ℝ)/q := by
    unfold markedMean
    congr 1
    have z : originalMean (M N) (fun Q r => ∑s : ZMod q,if admissible q Q r s then U Q r s else 0)=
        originalMean (M N) (fun _ _ => ((q-1:ℕ):ℝ)) := by
      apply le_antisymm
      all_goals
        apply originalMono
        intro Q hQ r _
      all_goals
        have Qpr := (fieldPrimeData hQ).1
        have qQ := (guard e q ehi qU).2.2.1.trans_lt (fieldPrimeData hQ).2.1
        have unit : (Q:ZMod q)≠0 := fun hz => qQ.ne
          ((Nat.prime_dvd_prime_iff_eq pr Qpr).mp ((ZMod.natCast_eq_zero_iff Q q).mp hz))
        first | exact (allowedCount (r:=r) unit).le | exact (allowedCount (r:=r) unit).ge
    exact z.trans (FifthOwnRationalPopulation.meanConst (M N) env _)
  have nonbad : G=(fun Q r s => U Q r s + (-1)*C Q r s) := by
    funext Q r s
    by_cases h : deficient q (y N) (M N) V Q r s <;> simp [G,C,U,h]
  have cprice := (law e q elo ehi pr qlo qU).1
  have csmall : exp (-(24/25:ℝ)*H N)≤1/6 := by
    rw [←exp_log (by norm_num : (0:ℝ)<1/6),exp_le_exp,
      log_div (by norm_num) (by norm_num),log_one,zero_sub]
    linarith only [late,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have rats : (2/3:ℝ)≤((q-1:ℕ):ℝ)/q := by
    apply (le_div_iff₀ qp).mpr
    have q1 : 1≤q := pr.pos
    rw [Nat.cast_sub q1]
    norm_num only [Nat.cast_one]
    have q3R : (3:ℝ)≤(q:ℝ) := by exact_mod_cast q3
    linarith only [q3R]
  change 1/2≤markedMean q (M N) G
  rw [nonbad,markedAdd,markedScale,Uexact,Cexact]
  linarith only [rats,cprice.trans csmall]

/-- The true root-marked mean of the actual ordinary count. On an original
good rational fibre, the only input needed from scalar smoothness is its
one-point mean on the same completed affine-root tape. -/
theorem lowerAtReference (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (α : ℝ) (αp : 0<α) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ, n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    let θ := printedTheta N e
    ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
    letI : Fact q.Prime := ⟨pr⟩
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let σ := ShortScorePhysicalWidth.sigma N
    let E := fun Q r (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
    let A := fun Q r v x => ScalarPopulations.ordinary (2^next N e θ)
      (FifthChildPointCase.value q Q r (f Q r) v x)
    ∀d : ℝ,0≤d →
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
      ¬deficient q (y N) (M N) V Q r s → ∀v∈childBox q (y N) (M N) V Q r s,
      d≤MainInternalPointReference.density N e q Q r θ v) →
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
      ¬deficient q (y N) (M N) V Q r s → ∀v∈childBox q (y N) (M N) V Q r s,
      α*MainInternalPointReference.density N e q Q r θ v≤finiteMean N.size σ (E Q r s) (A Q r v)) →
    let Z := fun Q r s x => ∑v∈childBox q (y N) (M N) V Q r s,A Q r v x
    let u := FifthIncomingPublic.originalSampler N large sp
    let M₀ := FifthIncomingPublic.markedMean u (M N) f (fun _ _ (_ : ZMod q) _ => 1)
    let EZ := FifthIncomingPublic.markedMean u (M N) f
      (fun Q r s xs => Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))
    1/8≤M₀ ∧ M₀≤3 ∧ (α/48)*m*d≤ EZ/M₀ := by
  filter_upwards [goodTags rh grh,OriginalMainNearTape.transfer,
    FifthIncomingPooledBudget.parentDenominatorLower rh,MainInternalRational.baseTop.eventually_ge_atTop 3]
    with N good tape many base3
  intro n e q deg elo ehi pr qL qU θ large sp f V m σ E A d d0 compare lower Z u M₀ EZ
  letI : Fact q.Prime := ⟨pr⟩
  let W := fun Q r (s : ZMod q) => (q:ℝ)*finiteMass N.size σ (E Q r s)
  let Gu := fun Q r (s : ZMod q) => if deficient q (y N) (M N) V Q r s then (0:ℝ) else 1
  have qp : (0:ℝ)<q := Nat.cast_pos.mpr pr.pos
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  have q2 : 2<q := (by decide : 2<3).trans_le (base3.trans qL)
  have qY : q≤childY N := qU.trans (Nat.pow_le_pow_right (by decide) ehi)
  have mark (Q r : ℕ) (s : ZMod q) (hs : admissible q Q r s) :
      0<finiteMass N.size σ (E Q r s) ∧ (1/4:ℝ)≤W Q r s ∧ W Q r s≤3 := by
    have t := tape n q Q r deg q2 qY (f Q r) s hs (fun _ => 0) (by simp)
    have divide : (q:ℝ)*(1/(4*(q:ℝ)))=1/4 := by field_simp [qp.ne'] <;> ring
    exact ⟨(div_pos zero_lt_one (mul_pos (by norm_num) qp)).trans_le t.1,
      divide ▸ mul_le_mul_of_nonneg_left t.1 qp.le,t.2.1⟩
  have law (F : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ) :
      FifthIncomingPublic.markedMean u (M N) f
        (fun Q r s xs => F Q r s (PhysicalFiniteSampler.decode (n+2) xs))=
      markedMean q (M N) (fun Q r s => W Q r s*finiteMean N.size σ (E Q r s) (F Q r s)) := by
    rw [OriginalMainCountAtPrintedStep.publicTape large sp,←sameTape E F (fun Q _ r _ s hs => (mark Q r s hs).1)]
  have massEq : M₀=markedMean q (M N) W := by
    apply (law (fun _ _ _ _ => 1)).trans
    apply le_antisymm
    all_goals
      apply markedMono
      intro Q _ r _ s hs
    all_goals
      rw [OriginalUniformBandMix.rootMeanConst _ (mark Q r s hs).1,mul_one]
  have goodMass := good e q elo ehi pr qL qU
  have Mlo : 1/8≤M₀ := by
    have h : markedMean q (M N) (fun Q r s => (1/4:ℝ)*Gu Q r s)≤M₀ := by
      rw [massEq]
      apply markedMono
      intro Q _ r _ s hs
      have t := (mark Q r s hs).2.1
      by_cases bad : deficient q (y N) (M N) V Q r s
      · dsimp only [Gu]; rw [if_pos bad,mul_zero]; linarith only [t]
      · simpa only [Gu,if_neg bad,mul_one] using t
    rw [markedScale] at h
    change 1/2≤markedMean q (M N) Gu at goodMass
    linarith only [h,goodMass]
  have Mhi : M₀≤3 := by
    rw [massEq]
    exact (markedMono q (M N) W _ (fun Q _ r _ s hs => (mark Q r s hs).2.2)).trans
      (markedConst q (M N) many.2.2.1 (by norm_num))
  have mp : 0≤m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  let C := α*m*d/8
  have C0 : 0≤C := div_nonneg (mul_nonneg (mul_nonneg αp.le mp) d0) (by norm_num)
  have burden : markedMean q (M N) (fun Q r s => C*Gu Q r s)≤EZ := by
    change _≤FifthIncomingPublic.markedMean u (M N) f
      (fun Q r s xs => Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))
    rw [law Z]
    apply markedMono
    intro Q hQ r hr s hs
    let S := childBox q (y N) (M N) V Q r s
    let Hq := finiteMean N.size σ (E Q r s)
    obtain ⟨wp,wlo,_⟩ := mark Q r s hs
    have F0 : 0≤Hq (Z Q r s) := by
      rw [←OriginalUniformBandMix.rootMeanConst _ wp 0]
      apply OriginalUniformBandMix.rootMeanMono sp jp _ wp.le
      intro x
      exact sum_nonneg (fun _ _ => (PhysicalSignedPhase.Test.unit (.ordinary (y:=2^next N e θ)) _).1)
    by_cases bad : deficient q (y N) (M N) V Q r s
    · dsimp only [Gu]
      rw [if_pos bad,mul_zero]
      exact mul_nonneg (mul_nonneg qp.le wp.le) F0
    · dsimp only [Gu]
      rw [if_neg bad,mul_one]
      have Slarge : m/2≤(S.card:ℝ) := by
        have p : m/2≤(childCount q (y N) (M N) V Q r s:ℝ) := le_of_not_gt (fun lt => bad ⟨hs,lt⟩)
        rw [childBoxCount hQ hr s hs] at p
        exact p
      have sum : (S.card:ℝ)*(α*d)≤Hq (Z Q r s) := by
        have term (v : ℕ×ℕ) (hv : v∈S) : α*d≤Hq (A Q r v) := by
          have data : d≤MainInternalPointReference.density N e q Q r θ v := by
            with_reducible exact compare Q hQ r hr s hs bad v hv
          have step : α*MainInternalPointReference.density N e q Q r θ v≤Hq (A Q r v) := by
            with_reducible exact lower Q hQ r hr s hs bad v hv
          exact (mul_le_mul_of_nonneg_left data αp.le).trans step
        have z := sum_le_sum (s:=S) term
        simp only [sum_const,nsmul_eq_mul] at z
        change _≤finiteMean N.size σ (E Q r s) (fun x => ∑v∈S,A Q r v x)
        rwa [OriginalUniformBandMix.rootMeanSum]
      have v := (mul_le_mul_of_nonneg_right Slarge (mul_nonneg αp.le d0)).trans sum
      have αd := mul_nonneg (div_nonneg mp (by norm_num : (0:ℝ)≤2)) (mul_nonneg αp.le d0)
      have vv := mul_le_mul wlo v αd (mul_nonneg qp.le wp.le)
      exact (show C=(1/4:ℝ)*(m/2*(α*d)) by dsimp only [C];ring).trans_le vv
  rw [markedScale] at burden
  have low := (mul_le_mul_of_nonneg_left goodMass C0).trans burden
  have positive := (by norm_num : (0:ℝ)<1/8).trans_le Mlo
  refine ⟨Mlo,Mhi,(le_div_iff₀ positive).mpr ?_⟩
  have k := mul_le_mul_of_nonneg_left Mhi (mul_nonneg (mul_nonneg (div_nonneg αp.le (by norm_num : (0:ℝ)≤48)) mp) d0)
  have id : α/48*m*d*3=C*(1/2) := by dsimp only [C];ring
  exact (k.trans_eq id).trans low

/-- The fixed saddle floor is a uniform choice of lower reference on the
same original marked field law. -/
theorem lowerGivenScalar (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (α : ℝ) (αp : 0<α) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ, n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    let θ := printedTheta N e
    ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
    letI : Fact q.Prime := ⟨pr⟩
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let σ := ShortScorePhysicalWidth.sigma N
    let E := fun Q r (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
    let A := fun Q r v x => ScalarPopulations.ordinary (2^next N e θ)
      (FifthChildPointCase.value q Q r (f Q r) v x)
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
      ¬deficient q (y N) (M N) V Q r s → ∀v∈childBox q (y N) (M N) V Q r s,
      α*MainInternalPointReference.density N e q Q r θ v≤finiteMean N.size σ (E Q r s) (A Q r v)) →
    let Z := fun Q r s x => ∑v∈childBox q (y N) (M N) V Q r s,A Q r v x
    let u := FifthIncomingPublic.originalSampler N large sp
    let M₀ := FifthIncomingPublic.markedMean u (M N) f (fun _ _ (_ : ZMod q) _ => 1)
    let EZ := FifthIncomingPublic.markedMean u (M N) f
      (fun Q r s xs => Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))
    1/8≤M₀ ∧ M₀≤3 ∧ (α/48)*m*exp (-(965/1000:ℝ)*H N)≤ EZ/M₀ := by
  filter_upwards [lowerAtReference rh grh α αp,MainInternalPointReference.point rh,
    OriginalMainRootedResidual.printedStep] with N mean ref step
  intro n e q deg elo ehi pr qL qU θ large sp f _V _m _σ _E _A lower _Z _u _M₀ _EZ
  letI : Fact q.Prime := ⟨pr⟩
  obtain ⟨θp,θU,ne,_⟩ := step e elo ehi
  apply mean n e q deg elo ehi pr qL qU large sp f (exp (-(965/1000:ℝ)*H N)) (exp_pos _).le _ lower
  intro Q hQ r hr s _ _ v hv
  with_reducible exact ref e q θ elo ehi θp θU ne pr.pos qU Q hQ r hr s v hv

end OriginalMainMeanNormalization

#print axioms OriginalMainMeanNormalization.goodTags
#print axioms OriginalMainMeanNormalization.lowerGivenScalar

#print axioms OriginalMainMeanNormalization.lowerAtReference
