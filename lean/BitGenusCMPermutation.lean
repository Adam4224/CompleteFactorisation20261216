module

public import BitGenusCMIndexLaw

@[expose] public section

/-! The Frobenius lift permutes projective coordinates in both directions up to nonzero factors. -/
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
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}


namespace Similitude.Lift
variable {p : ℕ} {S : L.Similitude p} (l : Lift N S)
include l

def Match (N : L.Normalized O) (S : L.Similitude p) (i j : M) :=
  ∃ a : κ O, a ≠ 0 ∧ ∀ x, N.coord (S.act x) i = a * N.coord x j ^ p

theorem match_both : (∀ i, ∃ j, Match N S i j) ∧ (∀ j, ∃ i, Match N S i j) := by
  obtain ⟨m,a,ha,e⟩ := l.comparison
  have h (i b : M) (f : S.A (L.ι b) = L.ι i) : Match N S i (b+m) := by
    refine ⟨a * red O (phase (half (L.ι b)) (half (L.ι m)))^p,
      mul_ne_zero ha (pow_ne_zero p (rho_ne O (L.hpoint b) (L.hpoint m))),fun x => ?_⟩
    rw [N.coord_tau l.frame,N.coord_tau l.frame,map_add,half_add]
    change red O (τ _ _ (S.A x.val + S.A x.val)) = _
    rw [← map_add,← f,show half (S.A (L.ι b)) = S.A (half (L.ι b)) by rw [half,half,map_smul]]
    exact S.translated_power l.frame (L.hpoint m).property e
      (L.hpoint b).property (L.rational.add_mem x.property x.property)
  constructor
  · intro i
    obtain ⟨b,g⟩ := S.adjoint_period i
    obtain ⟨n,hn⟩ := l.odd
    obtain ⟨d,hd,r⟩ := N.coord_index l.frame i (n • i)
    obtain ⟨c,hc,v⟩ := h (i + 2 • n • i) b (by
      rw [← g,l.dual,Nat.cast_smul_eq_nsmul,hn,add_smul,one_smul,mul_smul,add_comm,map_add,
        map_nsmul,map_nsmul])
    exact ⟨b+m,d*c,mul_ne_zero hd hc,fun x => by rw [r,v,mul_assoc]⟩
  · intro j
    obtain ⟨i,g⟩ := S.period (j-m)
    exact ⟨i,by simpa using h i (j-m) g⟩
end Similitude.Lift

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.Lift.match_both
