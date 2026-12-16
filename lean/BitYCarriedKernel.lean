module

public import BitYClassKernel
public import BitYPrivateInitRate
public import BitYCarriedRate

@[expose] public section

/-! From the rectangle's three retained lists to the actual six-argument
local-root body on a bounded input, with the original suffix as argument. -/
noncomputable section
namespace BitYCarried
open BitXCode BitYCost
open BitXCode (index nums)
open BitYSeedBuild (curry put)
open BitYSparseCode (idx)
open BitYClassBox (Good Kernel core args)
open KalaiOuterAcceptance (scale)
open KalaiBinaryClassCursor (Limits)
open KalaiCarriedFactors (coefficientFactors coefficient_coprime)
open KalaiLocalRootCRT (PrimePower moduli)
open KalaiPhysicalFilter (CoprimeChain)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 28000
variable {N K : ℕ} {L : Limits}

noncomputable def runBody :=
  YPrograms.code.KalaiLocalRootCRT.run.right.right.right.right.right.right

theorem run_eq : YPrograms.code.KalaiLocalRootCRT.run = curry 6 runBody := rfl

def room (N : ℕ) := span (scale N)

noncomputable def runEnv (N : ℕ) (L : Limits) (fs : List PrimePower) (bits : List Bool) (ρ : T) :=
  put [num N,pack fs,.nil,num L.blocks,num L.trials,.bits bits] (curry 6 runBody) ρ

def Run (N : ℕ) (L : Limits) (K : ℕ) :=
  ∀ fs, Fits (room N) fs → CoprimeChain (moduli fs) →
    ∀ bits ρ, ∃ y, Within runBody (runEnv N L fs bits ρ) y K

def kernelFee (N K : ℕ) := K+factorsFee (room N)+180

theorem kernelFee_rate {X : ℕ → Type} {f : Cost X} {a : ℝ} (r : Rate a f) :
    Rate a (fun N x => kernelFee N (f N x)) := by
  have w := span_rate (BitYPrivate.class_scale_rate (X:=X))
  exact (r.add ((factors_rate w).widen r.sign)).add ((Rate.c 180).widen r.sign)

noncomputable def argument := T.app (.app (.app (.app (.app (.app factorsCode
  (index 8)) (index 7)) (index 6)) (.literal .nil)) (.literal .nil)) (.literal .nil)

noncomputable def launch := T.app (.app (.app (.app (.app (.app
  YPrograms.code.KalaiLocalRootCRT.run (index 9)) argument) (.literal .nil))
    (index 2)) (index 1)) (index 0)

theorem launch_eq : core = launch.lam := rfl

theorem kernel (h : Run N L K) : Kernel N L (kernelFee N K) := by
  intro d u v hd hu hv ρ
  let fs := coefficientFactors d u v hd.1 hu.1 hv.1
  have b := loose hd.2 hu.2 hv.2
  let a := args N L d u v ρ
  rw [launch_eq]
  refine ⟨.pair launch a,Within.lam.mono (by unfold kernelFee; omega),?_⟩
  intro bits
  let e := push (.bits bits) launch a
  obtain ⟨y,hy⟩ := h fs (fitted hd.1 hu.1 hv.1 b) (coefficient_coprime d u v hd.1 hu.1 hv.1) bits e
  have n := idx 9 (num N) (env:=e) rfl
  have dz := idx 8 (nums d) (env:=e) rfl
  have uz := idx 7 (nums u) (env:=e) rfl
  have vz := idx 6 (nums v) (env:=e) rfl
  rw [vec_unique (nums_realized d)] at dz
  rw [vec_unique (nums_realized u)] at uz
  rw [vec_unique (nums_realized v)] at vz
  have z : Within argument e (pack fs) (18+16+14+1+1+1+factorsFee (room N)) :=
    factors_run hd.1 hu.1 hv.1 b dz uz vz .literal .literal .literal
  have l := idx 2 (num L.blocks) (env:=e) rfl
  have t := idx 1 (num L.trials) (env:=e) rfl
  have bit := idx 0 (.bits bits) (env:=e) rfl
  have whole : Within launch e y (kernelFee N K) := by
    unfold launch
    rw [run_eq]
    exact (Within.app (.app (.app (.app (.app (.app .lam n .lam) z .lam) .literal .lam)
      l .lam) t .lam) bit hy).mono (by unfold kernelFee; omega)
  exact ⟨y,Call.body whole⟩

end BitYCarried
#print axioms BitYCarried.kernel
