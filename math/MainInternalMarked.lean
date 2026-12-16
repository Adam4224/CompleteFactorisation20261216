module

public import MainInternalRationalMoment

@[expose] public section

/-! Astra 6.2. Actual marked field before any exceptional rational environments are removed. -/
noncomputable section
namespace MainInternalMarked
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthOwnRationalPopulation (mesh meshRanges timeTop)
open MainInternalRational FifthIncomingAllPrimes
open scoped Classical BigOperators Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

/-- Exact domination on the uniform finite rational law, for all nonnegative weights.
No lower bound on the probability of the root event is required. -/
theorem weighted (u : Sampler) {n q : ℕ} [Fact q.Prime] (M : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (q2 : 2<q) (wide : q≤u.σ)
    (small : (q:ℝ)≤exp ((u.j:ℝ)^2)) (g : ℕ→ℕ→ZMod q→ℝ)
    (nonnegative : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s,admissible q Q r s → 0≤g Q r s) :
    FifthIncomingPublic.markedMean u M f (fun Q r s _ => g Q r s)≤6*FifthChildRationalGrid.markedMean q M g := by
  let cap := (6:ℝ)/(q:ℝ)
  have h (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (s : ZMod q) :
      SamplerTransfer.vector u.mean (n+2) (fun xs => if FifthIncomingPublic.marked Q r (f Q r) s xs then g Q r s else 0)
        ≤cap*(if admissible q Q r s then g Q r s else 0) := by
    by_cases adm : admissible q Q r s
    · have eq : (fun xs => if FifthIncomingPublic.marked Q r (f Q r) s xs then g Q r s else 0)=
          (fun xs => g Q r s*(if FifthIncomingPublic.marked Q r (f Q r) s xs then 1 else 0)) := by
        funext xs
        split <;> simp_all only [if_true,if_false,mul_one,mul_zero]
      rw [eq,vectorScale,if_pos adm,mul_comm cap]
      exact mul_le_mul_of_nonneg_left (FifthIncomingPublic.actualRootCap u (f Q r) q2 wide small s) (nonnegative Q hQ r hr s adm)
    · have miss (xs) : ¬FifthIncomingPublic.marked Q r (f Q r) s xs := fun h => adm h.1
      simp only [miss,if_false,FifthWindowCase.vectorConst,adm,mul_zero,le_refl]
  unfold FifthIncomingPublic.markedMean
  simp_rw [vectorSum]
  apply (originalMono M _ (fun Q r => ∑s : ZMod q,cap*(if admissible q Q r s then g Q r s else 0))
    (fun Q hQ r hr => sum_le_sum (s:=univ) (fun s _ => h Q hQ r hr s))).trans_eq
  simp_rw [←mul_sum]
  rw [originalScale]
  unfold FifthChildRationalGrid.markedMean
  dsimp only [cap]
  ring

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,baseBits N≤e → e≤firstBits N → (pr : q.Prime) → 2^baseBits N<q → q≤2^e →
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (n : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
    (by letI : Fact q.Prime := ⟨pr⟩
        exact FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp) (M N) f
          (fun Q r s _ => (MainInternalRationalMoment.boxCount q (y N) (M N) (internalWidth N e) Q r s)^2) ≤
        66*(childReference q (y N) (M N) (internalWidth N e))^2) := by
  filter_upwards [MainInternalRationalMoment.original rh grh,incomingRootGuard] with N moment guard
  intro e q lo hi pr qlo qhi large sp n f
  letI : Fact q.Prime := ⟨pr⟩
  let t : Incoming N := ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨qlo,qhi.trans (Nat.pow_le_pow_right (by decide : 0<2) hi)⟩,pr⟩⟩
  obtain ⟨q2,wide,small⟩ := guard t
  let u := FifthIncomingPublic.originalSampler N large sp
  have before := weighted u (M N) f q2 wide small
    (fun Q r s => (MainInternalRationalMoment.boxCount q (y N) (M N) (internalWidth N e) Q r s)^2)
    (fun _ _ _ _ _ _ => sq_nonneg _)
  exact before.trans ((mul_le_mul_of_nonneg_left (moment e q lo hi pr qlo.le qhi) (by norm_num : (0:ℝ)≤6)).trans_eq (by ring))

end MainInternalMarked
#print axioms MainInternalMarked.original
