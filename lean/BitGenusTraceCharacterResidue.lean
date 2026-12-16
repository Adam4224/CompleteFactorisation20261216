module

public import BitGenusResidueEndpoint
public import CharacterAbel
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

/-! Astra 6.2. Match the trace field's ideal-series residue with the value
of its nonprincipal character factor at one. -/
noncomputable section
namespace BitGenusTraceCharacterResidue

open Filter CharacterPhases NumberField LPPActualClassNumber LPPActualPicard
open LPPTraceField LPPCMMajorOrder
open scoped Topology Polynomial

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (TracePolynomial a b))]

theorem actual (R : Regular p a b) (χ : Character (realDisc a b R.regular)) (non : χ≠1)
    (residue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (TraceOrder a b) s)
      (𝓝[>] 1) (𝓝 ((4 / Real.sqrt (realDisc a b R.regular)) *
        maximalInvariant (TraceOrder a b))))
    (factor : ∀ s : ℝ, 1<s →
      (↑(BitGenusIdealZeta.value (TraceOrder a b) s):ℂ) =
        riemannZeta (s:ℂ)*CharacterAbel.continued χ (s:ℂ)) :
    maximalInvariant (TraceOrder a b) =
      Real.sqrt (realDisc a b R.regular)/4*(CharacterAbel.continued χ 1).re := by
  let q := realDisc a b R.regular
  have dq : 1<q := (LPPActualIndexData.actual R).deltaReal_gt_one
  have qp : 0<q := Nat.zero_lt_of_lt dq
  have ofRealRight : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] (1:ℝ)) (𝓝 (1:ℂ)) := by
    have h : ContinuousAt (fun s : ℝ => (s:ℂ)) 1 := Complex.continuous_ofReal.continuousAt
    simpa only [Complex.ofReal_one] using h.tendsto.mono_left nhdsWithin_le_nhds
  have punctured : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ofRealRight
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (1:ℝ))] with s hs
    change (s:ℂ) ≠ (1:ℂ)
    intro e
    have he := congrArg Complex.re e
    simp only [Complex.ofReal_re,Complex.one_re] at he
    exact (ne_of_gt (show (1 : ℝ) < s from hs)) he
  have zlim := riemannZeta_residue_one.comp punctured
  have reg := (CharacterAbel.regular qp χ non (by norm_num : 0<(1:ℂ).re)).continuousAt
  have clim := reg.tendsto.comp ofRealRight
  have product : Tendsto (fun s : ℝ => ((s:ℂ)-1)*riemannZeta (s:ℂ)*CharacterAbel.continued χ (s:ℂ))
      (𝓝[>] 1) (𝓝 (CharacterAbel.continued χ 1)) := by
    simpa only [Function.comp_def,one_mul] using zlim.mul clim
  have eq : (fun s : ℝ => ((s:ℂ)-1)*riemannZeta (s:ℂ)*CharacterAbel.continued χ (s:ℂ)) =ᶠ[𝓝[>] 1]
      fun s => (↑((s-1)*BitGenusIdealZeta.value (TraceOrder a b) s):ℂ) := by
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (1:ℝ))] with s hs
    rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,factor s hs]
    ring
  have cgoal := product.congr' eq
  have realLim := (Complex.continuous_re.tendsto (CharacterAbel.continued χ 1)).comp cgoal
  have h : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (TraceOrder a b) s)
      (𝓝[>] 1) (𝓝 (CharacterAbel.continued χ 1).re) := by
    simpa only [Function.comp_def,Complex.ofReal_re] using realLim
  have ac := tendsto_nhds_unique residue h
  have qR : (0:ℝ)<realDisc a b R.regular := by exact_mod_cast qp
  have sq := (Real.sqrt_pos.mpr qR).ne'
  calc
    maximalInvariant (TraceOrder a b) =
        Real.sqrt (realDisc a b R.regular)/4 *
          ((4/Real.sqrt (realDisc a b R.regular))*maximalInvariant (TraceOrder a b)) := by
        field_simp [sq]
    _ = _ := by rw [ac]

end BitGenusTraceCharacterResidue

set_option linter.hashCommand false in
#print axioms BitGenusTraceCharacterResidue.actual
