module

public import MainExecutedNormHeight

@[expose] public section

/-! Astra 6.2. The support test for the numerical gate holds with
probability one under the original, truncated fair-bit coefficient draw. -/
noncomputable section
namespace MainExecutedCoefficientSupport
open Filter Finset FifthIncoming DyadicSearchTape FiniteGaussianCost
open MainExecutedNormHeight (Supported)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def Allowed (R : ℕ) (z : Option ℤ) := z.elim True (fun a=>a.natAbs≤R)

theorem pickAllowed (σ j i b : ℕ) : Allowed (radius σ j) (pick σ j i b) := by
  unfold pick
  split
  next _ =>
    change ((i:ℤ)-(radius σ j:ℤ)).natAbs≤radius σ j
    omega
  next => trivial

theorem repeatOnSupport {σ j : ℕ} (k : ℕ) (f g : Option ℤ→ℝ)
    (agree : ∀z,Allowed (radius σ j) z → f z=g z) : repeatMean σ j k f=repeatMean σ j k g := by
  induction k with
  | zero => exact agree none trivial
  | succ k ih =>
    unfold repeatMean
    apply congrArg (wordMean _ _)
    funext i b
    cases h : pick σ j i b with
    | none => exact ih
    | some z => exact agree _ (h ▸ pickAllowed σ j i b)

theorem vectorOnSupport {σ j : ℕ} (hp : 0<σ) (d : ℕ) (f g : List (Option ℤ)→ℝ)
    (agree : ∀xs,xs.length=d → (∀z∈xs,Allowed (radius σ j) z) → f xs=g xs) :
    DyadicCoefficientDraw.tape σ j d f=DyadicCoefficientDraw.tape σ j d g := by
  rw [←DyadicSearchTape.vectorLaw hp d]
  induction d generalizing f g with
  | zero => exact agree [] rfl (by simp)
  | succ d ih =>
    apply repeatOnSupport
    intro z hz
    apply ih
    intro xs len bounds
    exact agree (z::xs) (by simp [len]) (by
      intro w hw
      obtain h|h := List.mem_cons.mp hw
      · exact h ▸ hz
      · exact bounds w h)

theorem supportedOfReads (N : ℕ) (xs : List (Option ℤ))
    (bound : ∀z∈xs,Allowed (radius (ShortScorePhysicalWidth.sigma N) N.size) z) : Supported N xs := by
  intro i
  unfold drawCoordinate
  cases e : xs[i]? with
  | none => simp
  | some z =>
    have member := List.mem_of_getElem? e
    have b := bound z member
    cases z with
    | none => simp
    | some a => exact b

theorem original (N d : ℕ) (hp : 0<ShortScorePhysicalWidth.sigma N) (f g : List (Option ℤ)→ℝ)
    (agree : ∀xs,xs.length=d → Supported N xs → f xs=g xs) :
    DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size d f=
    DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size d g :=
  vectorOnSupport hp d f g (fun xs len h=>agree xs len (supportedOfReads N xs h))

end MainExecutedCoefficientSupport
#print axioms MainExecutedCoefficientSupport.original
