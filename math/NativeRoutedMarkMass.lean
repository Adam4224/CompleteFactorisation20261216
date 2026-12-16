module

public import NativeWeightedRoutedRooted

@[expose] public section

/-! Astra 6.2. The mass of the same native mark, for every actual incoming
request and every fixed base-form family. -/
noncomputable section
namespace NativeRoutedMarkMass
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalSignedRootTape OriginalMainLocalCount
open FifthIncomingAllPrimes (Incoming incomingData incomingRootGuard)
open FifthChildRationalGrid (markedMean markedMono markedScale)
open scoped Classical Topology BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem lower (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N → ∀q : Incoming N,
      ∀(f : ℕ→ℕ→FieldIncidences.Form (n+2)) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
        (1:ℝ)/8 ≤ @FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp)
          _ q.val ⟨(incomingData q).1.ne_zero⟩ (M N) f
          (fun _ _ (_ : ZMod q.val) _=>1) := by
  filter_upwards [OriginalMainMeanNormalization.goodTags rh grh,OriginalMainNearTape.transfer,incomingRootGuard]
    with N good tape guard
  intro n deg req f large sp
  let q := req.val
  have dat := incomingData req
  letI : Fact q.Prime := ⟨dat.1⟩
  let σ := ShortScorePhysicalWidth.sigma N
  let e := firstBits N
  let u := FifthIncomingPublic.originalSampler N large sp
  let E := fun Q r (s : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let W := fun Q r s=>(q:ℝ)*finiteMass N.size σ (E Q r s)
  let G := fun Q r (s : ZMod q)=>if deficient q (y N) (M N) (internalWidth N e) Q r s then (0:ℝ) else 1
  have Q0 : 0<(q:ℝ) := Nat.cast_pos.mpr dat.1.pos
  have mark (Q r : ℕ) (s : ZMod q) (hs : admissible q Q r s) :
      0<finiteMass N.size σ (E Q r s) ∧ (1/4:ℝ)≤W Q r s := by
    have t := tape n q Q r deg (guard req).1 dat.2.2 (f Q r) s hs (fun _ => 0) (by simp)
    have div : (q:ℝ)*(1/(4*(q:ℝ)))=1/4 := by field_simp [Q0.ne']
    exact ⟨(div_pos zero_lt_one (mul_pos (by norm_num) Q0)).trans_le t.1,
      div ▸ mul_le_mul_of_nonneg_left t.1 Q0.le⟩
  let funOne := fun (_ _ : ℕ) (_ : ZMod q) (_ : Fin (n+2)→ℤ) => (1:ℝ)
  have eq : FifthIncomingPublic.markedMean u (M N) f (fun _ _ (_ : ZMod q) _=>1)=markedMean q (M N) W := by
    change FifthIncomingPublic.markedMean u (M N) f
      (fun Q r s xs=>funOne Q r s (PhysicalFiniteSampler.decode (n+2) xs))=_
    rw [OriginalMainCountAtPrintedStep.publicTape large sp f funOne,
      ←sameTape E funOne (fun Q _ r _ s hs => (mark Q r s hs).1)]
    apply le_antisymm <;> apply markedMono <;> intro Q _ r _ s hs <;>
      rw [OriginalUniformBandMix.rootMeanConst _ (mark Q r s hs).1,mul_one]
  rw [eq]
  have h := markedMono q (M N) (fun Q r s=>(1/4:ℝ)*G Q r s) W (fun Q _ r _ t ht=>by
    have h := (mark Q r t ht).2
    dsimp only [G]
    split <;> linarith only [h])
  rw [markedScale] at h
  have g : 1/2≤markedMean q (M N) G := good e q (le_max_left _ _) le_rfl dat.1 dat.2.1.le dat.2.2
  linarith only [h,g]

end NativeRoutedMarkMass
