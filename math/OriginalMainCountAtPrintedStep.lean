module

public import OriginalMainLocalCount
public import FifthIncomingDebit

@[expose] public section

/-! Astra 6.2. The squared residual summed over actual public root marks
at every internal step of the printed main descent. -/
noncomputable section
namespace OriginalMainCountAtPrintedStep

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization MainInternalRational MainInternalPhysicalEndpoint
open OriginalMainCalibration OriginalMainRootedResidual OriginalMainLocalCount
open PhysicalPointTest OriginalSignedRootTape FifthIncomingPublic
open scoped Classical BigOperators Topology

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem nativeMask {d : ℕ} (R : Set (Fin d→ℤ)) (F : (Fin d→ℤ)→ℝ) :
    FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id R) (PhysicalFiniteSampler.read id F)=
      DyadicSearchLaw.completed (R.indicator F) := by
  funext xs
  let a := PhysicalFiniteSampler.decode d xs
  simp only [FiniteGaussianRoot.mask,PhysicalFiniteSampler.read,
    DyadicSearchLaw.completed,id_eq]
  by_cases hit : xs=VectorCoefficientLaw.listed a
  · rw [ite_eq_left hit]
    by_cases inside : a∈R
    · have accepted : PhysicalFiniteSampler.accepts id R xs := ⟨hit,inside⟩
      rw [ite_eq_left accepted,Set.indicator_of_mem inside]
    · have rejected : ¬PhysicalFiniteSampler.accepts id R xs := fun h => inside h.2
      rw [ite_eq_right rejected,Set.indicator_of_notMem inside]
  · have rejected : ¬PhysicalFiniteSampler.accepts id R xs := fun h => hit h.1
    rw [ite_eq_right hit,ite_eq_right rejected]

theorem publicTape {N d q M : ℕ} [Fact q.Prime]
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (f : ℕ→ℕ→FieldIncidences.Form (d+2)) (F : ℕ→ℕ→ZMod q→(Fin (d+2)→ℤ)→ℝ) :
    FifthIncomingPublic.markedMean (originalSampler N large sp) M f
        (fun Q r s xs => F Q r s (PhysicalFiniteSampler.decode (d+2) xs))=
      originalMean M (fun Q r => ∑s : ZMod q,if admissible q Q r s then
        DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (d+2)
          (DyadicSearchLaw.completed
            ((FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s).indicator (F Q r s))) else 0) := by
  let σ := ShortScorePhysicalWidth.sigma N
  let u := originalSampler N large sp
  have point (Q r : ℕ) (s : ZMod q) :
      SamplerTransfer.vector u.mean (d+2)
        (fun xs => if marked Q r (f Q r) s xs then F Q r s (PhysicalFiniteSampler.decode (d+2) xs) else 0)=
      if admissible q Q r s then DyadicCoefficientDraw.tape σ N.size (d+2)
        (DyadicSearchLaw.completed
          ((FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s).indicator (F Q r s))) else 0 := by
    by_cases hs : admissible q Q r s
    · rw [if_pos hs]
      let R := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
      rw [←nativeMask R (F Q r s),←originalSamplerTape N large sp]
      apply FifthIncomingDebit.vectorLength
      intro xs len
      have eq := FifthIncomingDebit.markSupport (f Q r) s hs len
      change (if marked Q r (f Q r) s xs then F Q r s (PhysicalFiniteSampler.decode (d+2) xs) else 0)=
        FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id R) (PhysicalFiniteSampler.read id (F Q r s)) xs
      exact if_congr eq rfl rfl
    · have miss (xs : List (Option ℤ)) : ¬marked Q r (f Q r) s xs := fun z => hs z.1
      simp only [miss,hs,if_false,FifthWindowCase.vectorConst]
  unfold FifthIncomingPublic.markedMean
  simp_rw [vectorSum]
  apply le_antisymm
  all_goals
    apply originalMono
    intro Q _ r _
    first
    | exact sum_le_sum (fun s _ => (point Q r s).le)
    | exact sum_le_sum (fun s _ => (point Q r s).ge)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop, ∀ (n e q : ℕ), n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0, ∀a : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let b := envelope N q V o.ask
    let Z := fun Q r s x => ∑v∈childBox q (y N) (M N) V Q r s,
      residual N (FifthSourceUnit.step Q r v).natAbs o.ask (FifthChildPairAtSearch.radius N q Q r v)
        (FifthChildPointCase.value q Q r (fieldForm a Q r) v x)
    (baseBits N<e → next N e θ<e) ∧ exp ((2/1000:ℝ)*H N)≤m*b ∧
    FifthIncomingPublic.markedMean (originalSampler N large sp) (M N) (fieldForm a)
      (fun Q r s xs => (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2)≤
      2*(D N)^(-7*B N)*(m*b)^2 := by
  filter_upwards [OriginalMainLocalCount.original rh grh ω ω0,printedStep,relativeDebt,
    OriginalMainNearTape.transfer,MainInternalRational.baseTop.eventually_ge_atTop 3] with
    N localCount step debt tape base3
  intro n e q deg elo ehi pr qlo qU rough θ o a large sp V m b Z
  letI : Fact q.Prime := ⟨pr⟩
  obtain ⟨θp,θU,ne,progress⟩ := step e elo ehi
  have q2 : 2<q := (by decide : 2<3).trans_le (base3.trans qlo)
  have qY : q≤childY N := qU.trans (Nat.pow_le_pow_right (by decide) ehi)
  have data := localCount n e q θ deg elo ehi θp θU ne pr qlo qU rough o a
  refine ⟨progress,data.1,?_⟩
  let σ := ShortScorePhysicalWidth.sigma N
  let E := fun Q r (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm a Q r) s
  have pos (Q r : ℕ) (s : ZMod q) (hs : admissible q Q r s) : 0<finiteMass N.size σ (E Q r s) := by
    have t := tape n q Q r deg q2 qY (fieldForm a Q r) s hs (fun _ => 0) (by simp)
    exact (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr pr.pos))).trans_le t.1
  rw [publicTape large sp (fieldForm a) (fun Q r s x => (Z Q r s x)^2)]
  rw [←sameTape E (fun Q r s x => (Z Q r s x)^2) (fun Q _ r _ s hs => pos Q r s hs)]
  exact data.2.trans (debt (m*b) data.1)

end OriginalMainCountAtPrintedStep

#print axioms OriginalMainCountAtPrintedStep.original
