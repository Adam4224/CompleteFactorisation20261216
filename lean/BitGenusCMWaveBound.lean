module

public import BitGenusCMCorrected

@[expose] public section

/-! Bound the corrected derivative on a square level via Fourier expansion. Strict bounds survive differentiation. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)


variable {N} {x y v : V} {μ : O.ValueGroup} {m n k : ℕ} {F H : V → ℂ}

theorem val_lt_mul {a b : ℂ} (ha : O.valuation a < 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a*b) < 1 := (val_mul le_rfl hb).trans_lt ha

theorem val_mul_lt {a b : ℂ} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a*b) < 1 := by rw [mul_comm]; exact val_lt_mul hb ha

theorem δ_sum {I : Type} [Fintype I] (c : I → ℂ) (H : I → V → ℂ)
    (h : ∀ i, Degree n (H i)) (N : L.Normalized O) (v z : V) :
    N.δ n (fun x => ∑ i, c i * H i x) v z = ∑ i, c i * N.δ n (H i) v z := by
  rw [δ,D_sum c H h,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [δ]
  ring

variable (h : N.Tests v μ) (T : N.Frame)
include h T

theorem Tests.wave [NeZero k] (uk : O.valuation k = 1)
    (hx : x ∈ L.rational) (t : Digits k) :
    O.valuation (N.δ (k^2) (N.wave k t) v x) ≤ μ := by
  let y := L.divide k (L.nth k t)
  have hy : y ∈ L.rational := L.rational_divide _
  have b : L.Bounded O N.f.unitary := fun _ hz => N.integral T.two hz
  have e : N.wave k t = fun z => shift 1 y N.f.unitary (k • z) := by
    funext z
    simp [Normalized.wave,τ,shift,y]
  rw [e]
  apply h.rescale T hx ((degree_one N.f).shifted y) (b.shifted hy 1)
  apply h.shifted T (L.rational.nsmul_mem hx k) hy
  have a := h.G_tor T hy (show k • L.proj y = 0 by
    rw [← map_nsmul,show k • y = _ from L.divide_mul (NeZero.ne k) _,L.proj_period])
  rwa [uk,one_mul] at a

theorem Tests.square [NeZero k] (hk : Even k) (uk : O.valuation k = 1)
    (lev : L.Level O (k^2) F) (hx : x ∈ L.rational) :
    O.valuation (N.δ (k^2) F v x) ≤ μ := by
  obtain ⟨c,hc,_,e⟩ := N.expansion hk uk lev
  rw [funext e,δ_sum c _ (fun t => (N.wave_level T.two hk t).hol)]
  obtain ⟨t,_,max⟩ := Finset.exists_max_image Finset.univ
    (fun t => O.valuation (c t * N.δ (k^2) (N.wave k t) v x)) Finset.univ_nonempty
  exact (O.valuation.map_sum_le max).trans (val_mul' (hc t) (h.wave T uk hx t))

omit h in
theorem Tests.square_lt (hv : N.Tests v 1) [NeZero k] (hk : Even k) (uk : O.valuation k = 1)
    (lev : L.Level O (k^2) F) (van : L.Vanishes O F) (hx : x ∈ L.rational) :
    O.valuation (N.δ (k^2) F v x) < 1 := by
  obtain ⟨c,_,hc,e⟩ := N.expansion hk uk lev
  rw [funext e,δ_sum c _ (fun t => (N.wave_level T.two hk t).hol)]
  exact val_sum_lt fun t => val_lt_mul (hc van t) (hv.wave T uk hx t)

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Tests.square_lt
