module

public import ProbeActualPrimeSums
public import ProbeExceptionalMass

@[expose] public section

/-! Astra 6.2. The two applications of effective Chebotarev and the
Stark gap on the actual prime-ideal population at the printed window. -/

noncomputable section
namespace ProbeExactLOTransfer
open NumberField Finset Real IsDedekindDomain Polynomial SignedCertificates PublicFieldSquares
open ProbeCanonicalPopulation ProbeActualPrimeSums ProbeExceptionalMass
open scoped NumberField Classical BigOperators

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
local notation "R" => (𝓞 K)
local notation "B" => (𝓞 L)
local notation "V" => HeightOneSpectrum R
local notation "d" => Module.finrank ℚ K

def baseTerm (_ : V) (_ : ℕ) : Prop := True

def inertTerm (L : Type*) [Field L] [NumberField L] [Algebra K L] (P : V) (m : ℕ) : Prop :=
  (Ideal.map (algebraMap R (𝓞 L)) P.asIdeal).IsPrime ∧ Odd m

inductive RelativeZero
  | absent
  | inherited
  | quadratic (β : Zero)

def inertMainAt (β : Option Zero) (zero : RelativeZero) (x : ℝ) : ℝ :=
  match zero with
  | .absent => x/2
  | .inherited => x/2 - value β x/2
  | .quadratic b => x/2 + value (some b) x/2

def loError (c : ℝ) (n y : ℕ) : ℝ :=
  (y : ℝ)*exp (-c*sqrt (log y/(n : ℝ)))

structure EndpointErrors (c : ℝ) (T : ℕ) (β : Option Zero) (zero : RelativeZero) : Prop where
  total : ∀ y ∈ ({ProbePrintedWindow.xNat T, ProbePrintedWindow.xNat T/2} : Finset ℕ),
    |vonMangoldtPrefix (baseTerm (K := K)) y - ((y : ℝ)-value β y)| ≤ loError c d y
  inert : ∀ y ∈ ({ProbePrintedWindow.xNat T, ProbePrintedWindow.xNat T/2} : Finset ℕ),
    |vonMangoldtPrefix (inertTerm (K := K) L) y - inertMainAt β zero y| ≤ loError c (2*d) y

def inertPrimes (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (x : ℕ) : Finset (PrimeWindow K x) :=
  (primeIdeals K x).filter (fun P => (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) P.val.asIdeal).IsPrime)

private theorem view_base (x : ℕ) : degreeOne (K := K) x baseTerm =
    ∑ p ∈ primeIdeals K x, log (idealNorm p.val) := by
  have all : (primeIdeals K x).filter (fun P => baseTerm P.val 1) = primeIdeals K x :=
    Finset.filter_true_of_mem (fun _ _ => trivial)
  unfold degreeOne
  rw [all]

private theorem view_inert (x : ℕ) : degreeOne (K := K) x (inertTerm L) =
    ∑ p ∈ inertPrimes K L x, log (idealNorm p.val) := by
  unfold degreeOne inertPrimes
  congr 1
  ext P
  have one : Odd (1 : ℕ) := by decide
  simp [inertTerm, one]

theorem window_counts {c : ℝ} {T : ℕ} (hc : 0 < c) (hT : 10 ≤ T)
    (wide : ProbeEffectiveWindow.threshold c 2 ≤ T) (dT : d ≤ T)
    (β : Option Zero) (zero : RelativeZero)
    (Stark : ∀ b : Zero, β = some b → 1/(4*(Nat.factorial d : ℝ)*(T : ℝ)) ≤ 1-(b : ℝ))
    (LO : EndpointErrors (K := K) (L := L) c T β zero) :
    let x := ProbePrintedWindow.xNat T
    let X := ProbeEffectiveWindow.window T
    let M := X/2 - mass β X
    let E := ProbePrintedWindow.error c d T
    X/(4*(Nat.factorial d : ℝ)) ≤ M ∧ E ≤ M/16 ∧
      |(∑ p ∈ primeIdeals K x, log (idealNorm p.val))-M| ≤ E ∧
      M/2-E ≤ ∑ p ∈ inertPrimes K L x, log (idealNorm p.val) := by
  dsimp only
  let x := ProbePrintedWindow.xNat T
  let X := ProbeEffectiveWindow.window T
  let M := X/2 - mass β X
  let E := ProbePrintedWindow.error c d T
  have dp : 0 < d := Module.finrank_pos
  have two : 0 < 2*d := by omega
  have hNat : 0 < x := by dsimp [x, ProbePrintedWindow.xNat]; positivity
  have left : x ∈ ({x, x/2} : Finset ℕ) := by simp
  have right : x/2 ∈ ({x, x/2} : Finset ℕ) := by simp
  have cx : (x : ℝ) = X := ProbePrintedWindow.cast_xNat T
  have hx : ((x/2 : ℕ) : ℝ) = X/2 := ProbePrintedWindow.cast_half_xNat hT
  have baseA := LO.total x left
  have baseB := LO.total (x/2) right
  have quadA := LO.inert x left
  have quadB := LO.inert (x/2) right
  simp only [loError, cx, hx] at baseA baseB quadA quadB
  have trimBase := exact_trimming (baseTerm (K := K)) hNat
  have trimQuad := exact_trimming (inertTerm (K := K) L) hNat
  simp only [cx] at trimBase trimQuad
  have estBase := ProbePrintedWindow.endpoint_errors hc hT dp (by omega : d ≤ 2*d) baseA baseB trimBase
  have estQuad := ProbePrintedWindow.endpoint_errors hc hT two (le_refl (2*d)) quadA quadB trimQuad
  have mainBase : (X-value β X) - (X/2-value β (X/2)) = M := by dsimp [M, mass]; ring
  rw [mainBase, view_base] at estBase
  have Mlo : X/(4*(Nat.factorial d : ℝ)) ≤ M := mass_lower_main β hT Stark
  have mSmall : E ≤ M/16 := by
    have margin := ProbePrintedWindow.margin hc wide dp dT
    have h := div_le_div_of_nonneg_right Mlo (by norm_num : (0:ℝ) ≤ 16)
    exact margin.trans (by simpa only [div_div,
      show (4 : ℝ) * Nat.factorial d * 16 = 64*Nat.factorial d by ring] using h)
  refine ⟨Mlo, mSmall, estBase, ?_⟩
  rw [view_inert] at estQuad
  obtain ⟨lower, _⟩ := abs_le.mp estQuad
  have jpos := mass_nonneg β (ProbeEffectiveWindow.window_pos T).le
  cases zero with
  | absent =>
    simp only [inertMainAt] at lower
    nlinarith only [lower, jpos]
  | inherited =>
    simp only [inertMainAt] at lower
    dsimp [M, E, mass]
    linarith only [lower]
  | quadratic b =>
    simp only [inertMainAt] at lower
    have ipos := mass_nonneg (some b) (ProbeEffectiveWindow.window_pos T).le
    dsimp [M, E, mass] at jpos ipos ⊢
    linarith only [lower, jpos, ipos]

end ProbeExactLOTransfer

#print axioms ProbeExactLOTransfer.window_counts
