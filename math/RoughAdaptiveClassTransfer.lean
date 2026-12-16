module

public import AdaptiveClassTape
public import LiteralFusedFinish
public import PublicReachedCoinLaw

@[expose] public section

/-! Retain the relative atom bound in the existing adaptive class-tape
comparison. The same plan uses the same fair suffix at every public flip.
This statement does not construct the plan of the initialized epoch. -/
noncomputable section
namespace RoughAdaptiveClassTransfer
open AdaptiveClassDraw FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open KalaiClassLaw KalaiOuterAcceptance ClassSamplerPrecision Filter
open scoped BigOperators Classical Topology

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → 3≤scale N → ∀ r R : ℕ,
      2≤r → 1≤R → 2*R*(19+4*scale N)≤2^r →
      let K := scale N
      let L := PhysicalRectangleRatio.limits K r (count K r)
      ∀ tree : Plan (Reduced N) R, ∃ B : ℕ, ∀ m, B≤m →
        (1-((19:ℝ)+4*K)*eps r)^R*ideal tree ≤
          uniform m (fun w => score (AdaptiveClassTape.execute
            (KalaiBinaryClassCursor.accepted rh grh N L) tree w).1) := by
  filter_upwards [BoundedClassDraw.original rh grh] with N hN
  intro odd large r R acc many precision
  dsimp only
  intro tree
  obtain ⟨q, conn, atoms⟩ := hN odd large r R acc many precision
  let δ := ((19:ℝ)+4*scale N)*eps r
  have cap : (R:ℝ)*δ≤1/2 := by simpa only [δ, ←mul_assoc] using accuracy precision
  have nn : 0≤δ := mul_nonneg (by positivity) (range acc).1
  have one : (1:ℝ)≤R := by exact_mod_cast many
  have cost : δ≤1/2 := (le_mul_of_one_le_left nn one).trans cap
  have comp := AdaptiveClassDraw.lower q (1-δ) (by linarith only [cost])
    (sub_le_self _ nn) atoms tree
  obtain ⟨B, limit⟩ := FairCursorLaw.original (AdaptiveClassTape.connected conn tree) score
  refine ⟨B, fun m room => ?_⟩
  rw [limit m room]
  exact comp

open PublicReachedCoinLaw PrivateVirtualUniform

/-- A history can be evaluated using a uniform book indexed only by its
public key. The event can still depend on the original history. -/
theorem projected_coordinate {History Key : Type*} [Fintype History]
    (key : History → Key) (Tape : Key → Type*) [∀ i, Fintype (Tape i)]
    [∀ i, Nonempty (Tape i)] (hit : ∀ h, Tape (key h) → Prop) (h : History) :
    (∑ book : Book key Tape,
      if hit h (book ⟨key h, reached key h⟩) then weight book else 0) =
      prob (hit h) := by
  classical
  rw [event_weight]
  have coord := prob_pi_at (A := fun i : ↥(logs key) => Tape i.val)
    ⟨key h, reached key h⟩ (hit h)
  exact (congrArg (fun F : Fintype (Book key Tape) => @prob _ F
    (fun book => hit h (book ⟨key h, reached key h⟩)))
    (Subsingleton.elim _ _)).trans coord

open PrivateCanonicalProduct PrivateSinglePass MainPrivateScreenScan PrivateWordProduct
open NativeMixedLedger NativeObservedArchive

/-- The fixed continuation in the existing class-word result cannot
advance the state returned by the fused driver. -/
theorem fixed_continuation_suffix {N raw k : ℕ} [NeZero N] {State : Type*}
    (draw : State → Option PairCode × State) (screen : Reply N Records)
    (caps : Caps) (state : State)
    (first second : NativePhysicalPrepared.Returned raw →
      MainInternalChildLoop.Outcome N (Family N k × LiteralReachedArchive.Payload k)) :
    (LiteralFusedFinish.run draw screen caps state first).2 =
      (LiteralFusedFinish.run draw screen caps state second).2 := rfl

end RoughAdaptiveClassTransfer

set_option linter.hashCommand false in
#print axioms RoughAdaptiveClassTransfer.original
set_option linter.hashCommand false in
#print axioms RoughAdaptiveClassTransfer.projected_coordinate
