module

public import BitGenusCMBox

@[expose] public section

/-! Nondegeneracy criterion for the reduced Kummer system. Four
independent integral endomorphisms of controlled growth prevent a
loss of torsion points. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)

def Recovers (A : Actions) : Prop :=
  ∀ u v : Fin 4 → ℕ, u ≠ v → ∃ c : ℕ, c ≠ 0 ∧
    ∀ x : V, N.good (combo A u x - combo A v x) → N.good (c • x)

variable (h₂ : O.valuation 2 = 1)
include h₂

theorem uniform {A : Actions} (ha : N.Recovers A) (r : ℕ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ i j : Cube r, i ≠ j → ∀ x : V,
      N.good (combo A (digits i) x - combo A (digits j) x) → N.good (c • x) := by
  have aux (p : Cube r × Cube r) :
      ∃ c : ℕ, c ≠ 0 ∧ (p.1 ≠ p.2 → ∀ x : V,
        N.good (combo A (digits p.1) x - combo A (digits p.2) x) → N.good (c • x)) := by
    by_cases e : p.1 = p.2
    · exact ⟨1,one_ne_zero,fun h => (h e).elim⟩
    obtain ⟨c,hc,recov⟩ := ha (digits p.1) (digits p.2)
      (fun q => e (funext fun i => Fin.ext (congrFun q i)))
    exact ⟨c,hc,fun _ => recov⟩
  choose d hd using aux
  refine ⟨∏ p, d p,Finset.prod_ne_zero_iff.mpr (fun p _ => (hd p).1),fun i j ne x hx => ?_⟩
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (i,j))
  rw [hk,mul_comm,mul_smul]
  exact (N.domain h₂).nsmul_mem ((hd (i,j)).2 ne x hx) k

theorem full {A : Actions} {C : ℕ} (h₁₆ : (16:κ O) ≠ 1)
    (per : Integral L A) (control : N.Controlled A C) (ha : N.Recovers A)
    {v : V} (hv : v ∈ L.rational) : N.good v := by
  by_contra bad
  have lt := lt_of_le_of_ne (N.size_le h₂ hv) (mt (N.size_one h₂ hv).mp bad)
  obtain ⟨n,x,hn,ev,h⟩ := N.start hv lt
  obtain ⟨r,s,hs,small,cnt⟩ := parameters n C
  obtain ⟨c,hc,hc'⟩ := N.uniform h₂ ha r
  obtain ⟨j,hj⟩ := h.escape hn ev h₂ s c hc
  let Y (t : Cube r) := combo A (digits t) (x (j+s))
  have size : den n s ^ 4 < Fintype.card (Cube r) * 2^s := by
    simpa [Cube] using cnt
  have b : 64*C*4^r*2 < 4^s := by rw [show 64*C*4^r*2 = 128*C*4^r by ring]; exact small
  obtain ⟨i,k,ne,g⟩ := h.pack h₂ hn ev h₁₆ hs size b j Y
    (fun t => combo_kill per (h _).killed _)
    (fun t u => N.combo_diff h₂ per control t u (h.rat hn _))
  exact hj (hc' i k ne _ g)

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.full
