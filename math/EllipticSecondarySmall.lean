module

public import EllipticSecondaryMass

@[expose] public section

/-! Astra 6.2. Exact finite exceptional-prime models for the secondary
order estimate, counted in the native short Weierstrass model. -/
namespace EllipticSecondarySmall
open FastEllipticModelFibres GuardedEllipticArithmetic GuardedEllipticTrial GuardedEllipticProbability
open Finset
variable {q : ℕ} [Fact q.Prime]
def count (a b : ZMod q) := ((univ : Finset (ZMod q × ZMod q)).filter
  (fun s=>s.2^2=s.1^3+a*s.1+b)).card
theorem order (a b : ZMod q) (ns : (model a b).Δ≠0) :
    Nat.card (model a b).toAffine.Point=count a b+1 := by
  classical
  have eq:=Nat.card_congr (pointEquiv (model a b) ns)
  letI : Fintype (AffineLocus (model a b)):=Fintype.ofFinite _
  letI : Fintype (model a b).toAffine.Point:=Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_unit] at eq
  rw [Nat.card_eq_fintype_card,eq,Nat.add_comm]
  congr 1
  apply Fintype.card_of_subtype
  intro z
  simp [modelEquation]
theorem witness (a b x y : ZMod q) (ns : (model a b).Δ≠0) (eq : y^2=x^3+a*x+b)
    (r : ℕ) (cop : (count a b+1).Coprime r) : 1≤Nat.card {t : Draw (ZMod q) // SecondGood r t} := by
  let P:=fun n : ℕ=>n.Coprime r
  let t: Raw (ZMod q) P:=(rawEquiv P).symm ⟨⟨(a,b),ns,by rw [order a b ns];exact cop⟩,
    ⟨(x,y),(modelEquation a b x y).mpr eq⟩⟩
  letI : Nonempty {t : Draw (ZMod q) // SecondGood r t}:=⟨t⟩
  exact Nat.card_pos
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
theorem five (r : ℕ) (pr : r.Prime) : 1≤Nat.card {t : Draw (ZMod 5) // SecondGood r t} := by
  by_cases h : r=2
  · subst r
    apply witness 4 2 3 1 <;> decide
  · apply witness 2 0 0 0
    · decide
    · decide
    · change Nat.Coprime 2 r
      exact (Nat.prime_two.coprime_iff_not_dvd).2 (fun dv=>h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dv).symm)
theorem seven (r : ℕ) (pr : r.Prime) : 1≤Nat.card {t : Draw (ZMod 7) // SecondGood r t} := by
  by_cases h : r=2
  · subst r
    apply witness 0 4 0 2 <;> decide
  · apply witness 0 6 1 0
    · decide
    · decide
    · change Nat.Coprime 4 r
      have two : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).2
        (fun dv=>h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dv).symm)
      exact Nat.Coprime.mul_left two two
end EllipticSecondarySmall
