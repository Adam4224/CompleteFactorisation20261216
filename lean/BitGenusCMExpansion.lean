module

public import BitGenusCMRescale

@[expose] public section

/-! Integral expansions at square levels. A section vanishing on
reduction has all its Fourier coefficients in the maximal ideal. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

def Vanishes (L : Periods M) (O : ValuationSubring ℂ) (F : V → ℂ) :=
  ∀ x ∈ L.rational, O.valuation (F x) < 1

theorem val_sum_lt {ι : Type} [Fintype ι] [Nonempty ι] {g : ι → ℂ}
    (h : ∀ i, O.valuation (g i) < 1) : O.valuation (∑ i, g i) < 1 := by
  obtain ⟨t,_,max⟩ := Finset.exists_max_image Finset.univ (fun t => O.valuation (g t))
    Finset.univ_nonempty
  exact (O.valuation.map_sum_le max).trans_lt (h t)

theorem Vanishes.translate (h : L.Vanishes O F) {a : V} (ha : a ∈ L.rational) :
    L.Vanishes O (τ a F) := fun _ hz => (translate_val ha hz _).trans_lt
      (h _ (L.rational.add_mem hz ha))

variable [NeZero k]
theorem Vanishes.project (h : L.Vanishes O F) (ε : Characteristic) :
    L.Vanishes O (L.project k ε F) := by
  intro z hz
  apply val_sum_lt
  intro t
  have e : O.valuation (L.χ ε (L.nth k t)) = 1 :=
    val_root O ⟨2,by decide,by rw [sq,L.χ_sq]⟩
  rw [map_mul,e,one_mul]
  exact h.translate (L.rational_period _) z hz

namespace Normalized
variable (N : L.Normalized O)

def wave (k : ℕ) (t : Digits k) (z : V) :=
  τ (L.divide k (L.nth k t)) N.f.unitary (k • z)

theorem expansion (hk : Even k) (uk : O.valuation k = 1) (lev : L.Level O (k^2) F) :
    ∃ c : Digits k → ℂ, (∀ t, O.valuation (c t) ≤ 1) ∧
      (L.Vanishes O F → ∀ t, O.valuation (c t) < 1) ∧
      ∀ z, F z = ∑ t, c t * N.wave k t z := by
  let A (z) := F (divV k z)
  let y (t) := L.divide k (L.nth k t)
  let G (t) := τ (-y t) A
  have h : L.Bounded O A := fun _ hz => lev.bound _ (divV_rat hz)
  have proj (t) : ∃ c : ℂ, O.valuation c ≤ 1 ∧
      ∀ z, L.project k N.char (G t) z = c * N.f.unitary z :=
    N.project_scalar hk (lev.hol.divide.translate _) (L.fixed_translate lev.law.enlarged _)
      (h.translate (L.rational.neg_mem (L.rational_divide _)))
  choose c hc using proj
  have e (t) : O.valuation (c t / (k:ℂ)^4) = O.valuation (c t) := by
    rw [map_div₀,map_pow,uk,one_pow,div_one]
  refine ⟨fun t => c t / (k:ℂ)^4,fun t => (e t).trans_le (hc t).1,?_,fun z => ?_⟩
  · intro zero t
    obtain ⟨x,hx,hunit⟩ := N.unit
    have small : L.Vanishes O A := fun _ hz => zero _ (divV_rat hz)
    have sg : L.Vanishes O (G t) := small.translate (L.rational.neg_mem (L.rational_divide _))
    have v := (sg.project (k := k) N.char) x ((L.rational_iff _).mpr ⟨2,by decide,hx⟩)
    rw [(hc t).2,hunit,mul_one] at v
    exact (e t).trans_lt v
  · apply mul_left_cancel₀ (show (k:ℂ)^4 ≠ 0 by exact pow_ne_zero _ (by exact_mod_cast NeZero.ne k))
    have a := L.inversion (k := k) N.char A (k • z)
    rw [show A (k • z) = F z by unfold A; rw [divV_mul]] at a
    rw [← a,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change τ (y t) (L.project k N.char (G t)) (k • z) =
      (k:ℂ)^4 * (c t / (k:ℂ)^4 * τ (y t) N.f.unitary (k • z))
    rw [τ,τ,(hc t).2]
    field_simp [show (k:ℂ) ≠ 0 by exact_mod_cast NeZero.ne k]

include N in
theorem rank_bound (h₂ : O.valuation 2 = 1) (hk : Even k) (uk : O.valuation k = 1)
    {ι : Type} [Fintype ι] (H : ι → V → ℂ) (lev : ∀ i, L.Level O (k^2) (H i))
    (li : LinearIndependent (κ O) (fun i (x : Q L) => red O (H i x.val))) :
    Fintype.card ι ≤ k^4 := by
  choose c hc using fun i => N.expansion hk uk (lev i)
  let W : (Digits k → κ O) →ₗ[κ O] (Q L → κ O) :=
    { toFun := fun g x => ∑ t, g t * red O (N.wave k t x.val)
      map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc] }
  let d (i : ι) (t) := red O (c i t)
  have eq : (fun i (x : Q L) => red O (H i x.val)) = W ∘ d := by
    funext i x
    have b (t) : O.valuation (N.wave k t x.val) ≤ 1 :=
      (square_basis_level N h₂ hk _).bound _ x.property
    rw [(hc i).2.2,red_sum _ (by
      intro t; rw [map_mul]
      exact (mul_le_mul_of_nonneg_right ((hc i).1 _) zero_le).trans (by rw [one_mul]; exact b _))]
    exact Finset.sum_congr rfl fun t _ => red_mul ((hc i).1 t) (b t)
  rw [eq] at li
  have le := (LinearIndependent.of_comp W li).fintype_card_le_finrank
  simpa [Digits,ZMod.card] using le

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.rank_bound
