module
public import QuarticStarkContract
public import GenusQuarticAndStark
public import RiemannJensen.Dedekind.ContinuedZeta
@[expose] public section

/-! Discharge the shared quartic Stark contract using the modern
Dedekind completion, its actual zero multiplicities and its subfield
zeta continuations. -/
namespace GenusQuarticStarkExport

open GenusWeilQuartic GenusQuarticResidue RiemannJensen

noncomputable def multiplicity (G : ℂ → ℂ) (_ : Differentiable ℂ G) (z : ℂ) : ℕ :=
  analyticOrderNatAt G z

theorem actual {p : ℕ} {a b : ℤ} (large : 8100 ≤ p) (box : InBox p a b)
    (regular : ¬ ∃ d : ℤ, d ^ 2 = a ^ 2 - 4 * b) :
    letI : Fact (Irreducible (Quartic p a b)) :=
      ⟨GenusWeilRegular.admissible large box regular⟩
    let K := QuarticField p a b
    QuarticStarkContract.Holds (IntermediateField ℚ K) (fun S => Module.finrank ℚ S)
      (dedekindDiscriminantAbs K) (invariant K) (realIdealSeries K)
      (fun S => realIdealSeries S) multiplicity := by
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨GenusWeilRegular.admissible large box regular⟩
  let K := QuarticField p a b
  have source : GenusQuarticAndStark.Conclusions K := GenusQuarticAndStark.actual large box regular
  obtain ⟨B, canonical⟩ := source.canonical
  unfold QuarticStarkContract.Holds
  refine ⟨entireDedekindXi K, source.entire, B, (fun S => analyticDedekindZeta S),
    source.functional, source.conjugate, source.endpoints, source.product,
    canonical, source.residue, ?_, source.descent⟩
  intro S
  refine ⟨analyticDedekindZeta_holomorphic S, ?_⟩
  intro x hx
  exact (analyticDedekindZeta_eq_raw S (x : ℂ) (show 1 < (x : ℂ).re from hx)).trans
    (GenusQuarticResidue.series S hx).symm

end GenusQuarticStarkExport

#print axioms GenusQuarticStarkExport.actual
