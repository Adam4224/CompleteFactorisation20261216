module

public import MainOriginalFibreMoment
public import OriginalMainMeanNormalization

@[expose] public section

/-! Astra 6.2. Conditional second moments integrated on the original
marked finite coefficient tape. The mark is charged just once. -/
noncomputable section
namespace MainMarkedFibreIntegration

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

theorem compare {N n q : ℕ} [Fact q.Prime]
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (g h : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ)
    (bound : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
      0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) E ∧
      finiteMean N.size (ShortScorePhysicalWidth.sigma N) E (g Q r s) ≤
        finiteMean N.size (ShortScorePhysicalWidth.sigma N) E (h Q r s)) :
    markedMean (originalSampler N large sp) (M N) f
      (fun Q r s xs => g Q r s (PhysicalFiniteSampler.decode (n+2) xs)) ≤
    markedMean (originalSampler N large sp) (M N) f
      (fun Q r s xs => h Q r s (PhysicalFiniteSampler.decode (n+2) xs)) := by
  let σ := ShortScorePhysicalWidth.sigma N
  let E := fun Q r (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  have law (F : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ) :
      markedMean (originalSampler N large sp) (M N) f
        (fun Q r s xs => F Q r s (PhysicalFiniteSampler.decode (n+2) xs)) =
      FifthChildRationalGrid.markedMean q (M N) (fun Q r s =>
        (q:ℝ)*finiteMass N.size σ (E Q r s)*finiteMean N.size σ (E Q r s) (F Q r s)) := by
    rw [OriginalMainCountAtPrintedStep.publicTape large sp,←sameTape E F
      (fun Q hQ r hr s hs => (bound Q hQ r hr s hs).1)]
  rw [law g,law h]
  apply FifthChildRationalGrid.markedMono
  intro Q hQ r hr s hs
  obtain ⟨pos,le⟩ := bound Q hQ r hr s hs
  exact mul_le_mul_of_nonneg_left le (mul_nonneg (Nat.cast_nonneg _) pos.le)

/-- Pass a conditional ratio bound to the actual squared observation on
the same tape. The rejected rational fibres and root-failure atoms have
the original total mass. -/
theorem restricted {N n q : ℕ} [Fact q.Prime]
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Z : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ)
    (bad : ℕ→ℕ→ZMod q→Prop) [∀Q r s,Decidable (bad Q r s)]
    (c : ℝ) (μ : ℕ→ℕ→ZMod q→ℝ)
    (per : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
      0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) E ∧
      (bad Q r s → finiteMean N.size (ShortScorePhysicalWidth.sigma N) E
        (fun x => (Z Q r s x)^2)/(μ Q r s)^2≤c)) :
    let u := originalSampler N large sp
    markedMean u (M N) f (fun Q r s xs => if bad Q r s then
        (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2/(μ Q r s)^2 else 0) ≤
      c*markedMean u (M N) f (fun Q r s _ => if bad Q r s then 1 else 0) := by
  intro u
  let g := fun Q r (s : ZMod q) (x : Fin (n+2)→ℤ) =>
    if bad Q r s then (Z Q r s x)^2/(μ Q r s)^2 else 0
  let h := fun Q r (s : ZMod q) (_ : Fin (n+2)→ℤ) => c*(if bad Q r s then (1:ℝ) else 0)
  rw [←scaleOnMarks]
  apply compare large sp f g h
  intro Q hQ r hr s hs E
  obtain ⟨pos,price⟩ := per Q hQ r hr s hs
  refine ⟨pos,?_⟩
  by_cases b : bad Q r s
  · simp only [g,h,if_pos b,mul_one]
    have div : (fun x => (Z Q r s x)^2/(μ Q r s)^2) =
        (fun x => (1/(μ Q r s)^2)*(Z Q r s x)^2) := by funext x; ring
    rw [div,OriginalUniformBandMix.rootMeanScale,OriginalUniformBandMix.rootMeanConst E pos c]
    calc
      _ = finiteMean N.size (ShortScorePhysicalWidth.sigma N) E (fun x => (Z Q r s x)^2)/(μ Q r s)^2 := by ring
      _ ≤ c := price b
  · simp only [g,h,if_neg b,mul_zero,le_refl]

end MainMarkedFibreIntegration
#print axioms MainMarkedFibreIntegration.restricted
