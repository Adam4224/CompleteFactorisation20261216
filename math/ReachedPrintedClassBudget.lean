module

public import ReachedPrivatePlan
public import Mathlib.Data.Nat.Size
public import BoundedClassVector

@[expose] public section

/-! Astra 6.2. At the precision actually printed for the class sampler,
one multiplicative loss of at most a quarter covers all reached private
draws and the public choices between them. -/
noncomputable section
namespace ReachedPrintedClassBudget
open BoundedClassVector ClassSamplerPrecision KalaiOuterAcceptance
open ReachedPrivatePlan AdaptiveClassDraw FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open MainPrivateScreenScan Filter
open scoped Classical Topology

theorem retention (K R : ℕ) (many : 1≤R) :
    (3/4:ℝ)≤(1-((19:ℝ)+4*K)*eps (precisionBits K R))^R := by
  let r:=precisionBits K R
  let δ:=((19:ℝ)+4*K)*eps r
  have precision : 2*(2*R)*(19+4*K)≤2^r := by
    dsimp only [r,precisionBits]
    rw [pow_add,pow_add,show 2*(2*R)=4*R by omega]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.lt_size_self R).le) (Nat.lt_size_self _).le
  have h:=accuracy precision
  push_cast at h
  have paid : (R:ℝ)*δ≤1/4 := by dsimp [δ]; linarith only [h]
  have nn : 0≤δ := mul_nonneg (by positivity) (range (precisionBits_ok K R).1).1
  have count : (1:ℝ)≤R := by exact_mod_cast many
  have small : δ≤1/4 := (le_mul_of_one_le_left nn count).trans paid
  have b:=one_add_mul_le_pow (a := -δ) (by linarith only [small]) R
  change (3/4:ℝ)≤(1-δ)^R
  rw [←sub_eq_add_neg] at b
  linarith only [b,paid]

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → 3≤scale N → ∀[NeZero N] {k raw : ℕ}
    (readSlot : Screen N) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw→Reader (ReachedPublicCursor.Public N k)),
    let K:=scale N
    let r:=precisionBits K (raw+1)
    let L:=PhysicalRectangleRatio.limits K r (count K r)
    let p:=plan readSlot caps afterRows
    ∃B : ℕ,∀m,B≤m → (3/4:ℝ)*ideal p≤
      uniform m (fun w=>score (AdaptiveClassTape.execute (KalaiBinaryClassCursor.accepted rh grh N L) p w).1) := by
  filter_upwards [ReachedPrivatePlan.bound rh grh] with N h
  intro odd large nonzero k raw readSlot caps afterRows
  have acc:=precisionBits_ok (scale N) (raw+1)
  obtain ⟨B,price⟩:=h odd large acc.1 acc.2 readSlot caps afterRows
  exact ⟨B,fun m room=>(mul_le_mul_of_nonneg_right (retention (scale N) (raw+1) (by omega))
    (AdaptiveClassDraw.nonneg (plan readSlot caps afterRows))).trans (price m room)⟩

end ReachedPrintedClassBudget
set_option linter.hashCommand false in
#print axioms ReachedPrintedClassBudget.actual
