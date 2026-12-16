module

public import MainMarkedFibreIntegration
public import MainInternalMarked

@[expose] public section

/-! Astra 6.2. Reassemble the observed count from the signed physical
residual and the clipped proxy of each site on the very same field. -/
noncomputable section
namespace MainGlobalCountMoment
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- Cauchy on a realized finite list followed by the finite rooted expectation.
There is no independence premise between the sites. -/
theorem rootedSquare {ι : Type*} {d j σ : ℕ} (R : Set (Fin d→ℤ))
    (sp : 0<σ) (jp : 0<j) (rp : 0<finiteMass j σ R)
    (P : Finset ι) (A : ι→(Fin d→ℤ)→ℝ) (b : ℝ)
    (point : ∀v∈P,finiteMean j σ R (fun x=>(A v x)^2)≤b) :
    finiteMean j σ R (fun x=>(∑v∈P,A v x)^2)≤(P.card:ℝ)^2*b := by
  have count := Nat.cast_nonneg (α:=ℝ) P.card
  calc
    _ ≤ finiteMean j σ R (fun x=>(P.card:ℝ)*(∑v∈P,(A v x)^2)) :=
      OriginalUniformBandMix.rootMeanMono sp jp R rp.le (fun x =>
        sq_sum_le_card_mul_sum_sq (s:=P) (f:=fun v=>A v x))
    _ = (P.card:ℝ)*(∑v∈P,finiteMean j σ R (fun x=>(A v x)^2)) := by
      rw [OriginalUniformBandMix.rootMeanScale,OriginalUniformBandMix.rootMeanSum]
    _ ≤ (P.card:ℝ)*(∑_v∈P,b) := mul_le_mul_of_nonneg_left (sum_le_sum point) count
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

theorem assemble {d q M : ℕ} [NeZero q] (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form d)
    (Z F A : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ)
    (parts : ∀Q r s xs,Z Q r s xs=F Q r s xs+A Q r s xs) :
    markedMean u M f (fun Q r s xs=>(Z Q r s xs)^2)≤
      2*(markedMean u M f (fun Q r s xs=>(F Q r s xs)^2)+
         markedMean u M f (fun Q r s xs=>(A Q r s xs)^2)) := by
  rw [←addOnMarks,←scaleOnMarks]
  apply orderedOnMarks
  intro Q _ r _ s xs _
  rw [parts]
  nlinarith only [sq_nonneg (F Q r s xs-A Q r s xs)]

theorem onOriginal {N n e q : ℕ} [Fact q.Prime] (θ : ℝ) (A : BaseFamily N n)
    (o : Request (next N e θ)) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (dom : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) s
      0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) E ∧
      ∀v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
      let z := FifthChildPointCase.value q Q r (fieldForm A Q r) v
      let h := (FifthSourceUnit.step Q r v).natAbs
      let X := FifthChildPairAtSearch.radius N q Q r v
      finiteMean N.size (ShortScorePhysicalWidth.sigma N) E
        (fun x=>((test o).read (z x)-residual N h o X (z x))^2)≤65*(density N q Q r o v)^2)
    (rat : let V:=internalWidth N e
      markedMean (originalSampler N large sp) (M N) (fieldForm A)
        (fun Q r s _ => (MainInternalRationalMoment.boxCount q (y N) (M N) V Q r s)^2)≤
        66*(childReference q (y N) (M N) V)^2)
    (signed : let V:=internalWidth N e
      let T:=childReference q (y N) (M N) V*envelope N q V o
      let F:=fun Q r s x => ∑v∈childBox q (y N) (M N) V Q r s,
        residual N (FifthSourceUnit.step Q r v).natAbs o (FifthChildPairAtSearch.radius N q Q r v)
          (FifthChildPointCase.value q Q r (fieldForm A Q r) v x)
      markedMean (originalSampler N large sp) (M N) (fieldForm A)
        (fun Q r s xs=>(F Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2)
        ≤2*(D N)^(-7*B N)*T^2) :
    let V:=internalWidth N e
    let T:=childReference q (y N) (M N) V*envelope N q V o
    let Z:=MainOriginalFibreMoment.hits (e:=e) (q:=q) N θ A o
    markedMean (originalSampler N large sp) (M N) (fieldForm A)
       (fun Q r s xs=>(Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2)
       ≤(4*(D N)^(-7*B N)+8580)*T^2 := by
  intro V T Z
  let m := childReference q (y N) (M N) V
  let b := envelope N q V o
  let P := childBox q (y N) (M N) V
  let f := fieldForm A
  let σ := ShortScorePhysicalWidth.sigma N
  let u := originalSampler N large sp
  let dec := PhysicalFiniteSampler.decode (n+2)
  let E := fun Q r (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let S := fun Q r v x=>residual N (FifthSourceUnit.step Q r v).natAbs o (FifthChildPairAtSearch.radius N q Q r v)
    (FifthChildPointCase.value q Q r (f Q r) v x)
  let A' := fun Q r v x=>(test o).read (FifthChildPointCase.value q Q r (f Q r) v x)-S Q r v x
  let F := fun Q r (s : ZMod q) x =>∑v∈P Q r s,S Q r v x
  let U := fun Q r (s : ZMod q) x =>∑v∈P Q r s,A' Q r v x
  let cnt := fun Q r (s : ZMod q)=>(P Q r s).card
  let fac := 65*b^2
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  have vc : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
      0<finiteMass N.size σ (E Q r s) ∧ finiteMean N.size σ (E Q r s) (fun x=>(U Q r s x)^2)≤
      finiteMean N.size σ (E Q r s) (fun _=>fac*(cnt Q r s:ℝ)^2) := by
    intro Q hQ r hr s hs
    obtain ⟨rp,each⟩ := dom Q hQ r hr s hs
    refine ⟨rp,?_⟩
    rw [OriginalUniformBandMix.rootMeanConst _ rp]
    have site (v : ℕ×ℕ) (hv : v∈P Q r s) :
        finiteMean N.size σ (E Q r s) (fun x=>(A' Q r v x)^2)≤fac := by
      have den := boundEnvelope N q V o Q r s hQ hr v hv
      exact (each v hv).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (refNonneg _ _ _) den 2) (by norm_num : (0:ℝ)≤65))
    exact (rootedSquare (E Q r s) sp jp rp (P Q r s) (A' Q r) fac site).trans_eq (mul_comm _ _)
  have cap := MainMarkedFibreIntegration.compare large sp f
    (fun Q r s x=>(U Q r s x)^2) (fun Q r s _=>fac*(cnt Q r s:ℝ)^2) vc
  change markedMean u (M N) f (fun Q r s xs=>(U Q r s (dec xs))^2)≤
    markedMean u (M N) f (fun Q r s _=>fac*(cnt Q r s:ℝ)^2) at cap
  rw [scaleOnMarks] at cap
  have cost := cap.trans (mul_le_mul_of_nonneg_left rat (mul_nonneg (by norm_num : (0:ℝ)≤65) (sq_nonneg b)))
  have total := assemble (M:=M N) u f (fun Q r s xs=>Z Q r s (dec xs)) (fun Q r s xs=>F Q r s (dec xs))
    (fun Q r s xs=>U Q r s (dec xs)) (by
      intro Q r s xs
      change (∑v∈P Q r s,(test o).read (FifthChildPointCase.value q Q r (f Q r) v (dec xs)))=_
      simp only [F,U,A',sum_sub_distrib]
      ring)
  apply total.trans
  calc
    _ ≤ 2*((2*(D N)^(-7*B N))*T^2+fac*(66*m^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add signed cost) (by norm_num)
    _ = _ := by dsimp only [fac,T,m,b]; ring

end MainGlobalCountMoment
#print axioms MainGlobalCountMoment.onOriginal
