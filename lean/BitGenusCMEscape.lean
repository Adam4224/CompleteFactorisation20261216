module

public import BitGenusCMGrid

@[expose] public section

/-! No fixed nonzero integer can kill a tail of the extremal sequence
modulo the good subgroup. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)

def image (N : L.Normalized O) (h₂ : O.valuation 2 = 1) := (N.domain h₂).map L.proj

theorem image_iff (h₂ : O.valuation 2 = 1) (x : V) :
    L.proj x ∈ N.image h₂ ↔ N.good x := by
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  change N.good y at hy
  have hx : x ∈ L.rational := by
    rw [L.rational_iff,← e]
    exact (L.rational_iff _).mp hy.1
  exact (N.size_one h₂ hx).mp ((N.size_eq hy.1 e).symm.trans ((N.size_one h₂ hy.1).mpr hy))

theorem sequence.escape {N : L.Normalized O} {n : ℕ} {x : ℕ → V} (h : N.sequence n x)
    (hn : 0 < n) (ev : Even n) (h₂ : O.valuation 2 = 1) (s c : ℕ) (hc : c ≠ 0) :
    ∃ j, ¬ N.good (c • x (j+s)) := by
  by_contra! no
  let : NeZero c := ⟨hc⟩
  let I := Fin (c^4+1)
  let y (i : I) := L.proj (x (i.val+s))
  let d := den n (c^4+s)
  let : NeZero d := ⟨(den_pos hn _).ne'⟩
  have killed (i : I) : d • y i = 0 := by
    have le : i.val+s ≤ c^4+s := by have := i.isLt; omega
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le le
    have de : d = 2^r * den n (i.val+s) := by
      unfold d den
      rw [e,pow_add]
      ring
    rw [de,mul_smul,show den n (i.val+s) • y i = 0 from (h _).killed,smul_zero]
  have bad (i : I) : c • y i ∈ N.image h₂ := by
    unfold y
    rw [← map_nsmul,N.image_iff]
    exact no _
  have dis (i j : I) (h' : y i - y j ∈ N.image h₂) : i = j := by
    rcases lt_trichotomy i.val j.val with lt|eq|lt
    · exfalso
      exact h.distinct hn ev h₂ (Nat.add_lt_add_right lt s)
        ((N.image_iff h₂ _).mp (by rw [map_sub]; exact h'))
    · exact Fin.ext eq
    · exfalso
      exact h.distinct hn ev h₂ (Nat.add_lt_add_right lt s)
        ((N.image_iff h₂ _).mp (by
          rw [map_sub,← neg_sub]
          exact (N.image h₂).neg_mem h'))
  have le := coset_bound (N.image h₂) y killed bad dis
  rw [Fintype.card_fin] at le
  omega

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.sequence.escape
