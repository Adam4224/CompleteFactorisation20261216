module

public import BitCMReduce
public import BitGenusWittValuation
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

@[expose] public section

/-! A complex quadratic period with a chosen valuation above the prime. -/
noncomputable section
namespace BitCMPlace
open BitGenusCM BitCMReduce
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 500000

private theorem place (p : ℕ) [Fact p.Prime] : ∃ O : ValuationSubring ℂ, CharP (κ O) p := by
  have hp : p.Prime := Fact.out
  have nz : (p:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have prime : (Ideal.span {(p:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime nz).mpr (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))
  obtain ⟨O,hO⟩ := BitGenusWittValuation.dominates (Int.castRingHom ℂ)
    (by intro x y h; exact_mod_cast (show (x:ℂ) = (y:ℂ) from h)) _ prime
  have val := (hO (p:ℤ)).2.mpr (Ideal.subset_span (Set.mem_singleton _))
  change O.valuation ((p:ℤ):ℂ) < 1 at val
  rw [Int.cast_natCast] at val
  refine ⟨O,?_⟩
  rw [CharP.charP_iff_prime_eq_zero hp,← red_nat]
  exact (red_eq_zero (val_nat _ _)).mpr val

private theorem integral (O : ValuationSubring ℂ) {p t : ℕ} {x : ℂ}
    (h : x^2 = (t:ℂ)*x-p) : O.valuation x ≤ 1 := by
  by_contra! gt
  have bound : O.valuation x ^ 2 ≤ O.valuation x := by
    rw [← map_pow,h,sub_eq_add_neg]
    apply O.valuation.map_add_le
    · rw [map_mul]
      exact mul_le_of_le_one_left zero_le (val_nat O t)
    · rw [Valuation.map_neg]
      exact (val_nat O p).trans gt.le
  have lt := pow_lt_pow_right₀ gt (by decide : 1 < (2:ℕ))
  rw [pow_one] at lt
  exact lt.not_ge bound

private theorem choose_root (O : ValuationSubring ℂ) (p t : ℕ) [CharP (κ O) p] :
    ∃ α : ℂ, α^2 = (t:ℂ)*α-p ∧ Red O α 0 := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((t:ℂ)^2-4*p) (by decide : 0<2)
  let x := ((t:ℂ)+w)/2
  have hx : x^2 = (t:ℂ)*x-p := by
    unfold x
    linear_combination (1/4 : ℂ)*hw
  have rx : Red O x (red O x) := ⟨integral O hx,rfl⟩
  have ry := (Red.nat O t).sub rx
  have prod := rx.mul ry
  have eq : x*((t:ℂ)-x) = p := by linear_combination -hx
  rw [eq] at prod
  have zero := prod.unique (Red.nat O p)
  rw [CharP.cast_eq_zero (κ O) p] at zero
  rcases mul_eq_zero.mp zero with h|h
  · exact ⟨x,hx,h ▸ rx⟩
  · refine ⟨(t:ℂ)-x,?_,h ▸ ry⟩
    linear_combination hx

private theorem nonreal {p t : ℕ} {α : ℂ} (small : t^2 < p)
    (eq : α^2 = (t:ℂ)*α-p) (r : ℝ) : (r:ℂ) ≠ α := by
  intro e
  rw [← e] at eq
  have rel : r^2 = (t:ℝ)*r-p := by exact_mod_cast eq
  have lt : (t:ℝ)^2 < p := by exact_mod_cast small
  nlinarith [sq_nonneg (2*r-(t:ℝ))]

theorem setup {p t : ℕ} [Fact p.Prime] (pos : 0 < t) (small : t^2 < p) :
    ∃ (O : ValuationSubring ℂ) (L : PeriodPair) (α : ℂ),
      CharP (κ O) p ∧ L.ω₁ = 1 ∧ L.ω₂ = α ∧ α ≠ 0 ∧ α^2=(t:ℂ)*α-p ∧
      Red O α 0 ∧ Red O ((t:ℂ)-α) (t : κ O) ∧ O.valuation ((t:ℂ)-α) = 1 ∧
      (∀ x ∈ L.lattice, α*x ∈ L.lattice) := by
  obtain ⟨O,char⟩ := place p
  obtain ⟨α,eq,redα⟩ := choose_root O p t
  have nreal := nonreal small eq
  have ne : α ≠ 0 := by simpa using (nreal 0).symm
  have li : LinearIndependent ℝ ![(1:ℂ),α] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro r
    simpa only [Complex.real_smul,mul_one] using nreal r
  let L : PeriodPair := ⟨1,α,li⟩
  have comp : Red O ((t:ℂ)-α) (t : κ O) := by simpa using (Red.nat O t).sub redα
  have tn : (t : κ O) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (κ O) p]
    exact Nat.not_dvd_of_pos_of_lt pos (by nlinarith)
  refine ⟨O,L,α,char,rfl,rfl,ne,eq,redα,comp,comp.unit tn,?_⟩
  intro x hx
  obtain ⟨m,n,rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨-n*p,m+n*t,?_⟩
  dsimp only [L]
  push_cast
  linear_combination -(n:ℂ)*eq

end BitCMPlace
#print axioms BitCMPlace.setup
