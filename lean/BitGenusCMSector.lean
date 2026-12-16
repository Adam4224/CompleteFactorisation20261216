module

public import BitGenusCMSemicharacter

@[expose] public section

/-! The two candidates for Frobenius have matching multipliers after a half-period translation. -/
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


variable {p : ℕ}

structure Sector (N : L.Normalized O) (p : ℕ) (c : M → ℂ) (F : V → ℂ) : Prop where
  hol : Degree p F
  bound : L.Bounded O F
  flat : N.Horizontal p F
  law : ∀ m z, F (z+L.ι m) = c m * phase (L.ι m) z ^ p * F z
  even : ∀ m, c (m+m) = 1
  unit : ∀ m, O.valuation (c m) = 1

namespace Similitude
variable (S : L.Similitude p)

def signs (ε : Characteristic) (m : M) := L.χ ε (S.onPeriod m)

theorem signs_even (m : M) : S.signs ε (m+m) = 1 := by
  rw [signs,S.onPeriod_add,L.χ_twice]

theorem signs_unit (O : ValuationSubring ℂ) (m : M) : O.valuation (S.signs ε m) = 1 :=
  val_root O ⟨2,by decide,by rw [sq,signs,L.χ_sq]⟩

variable (T : N.Frame) (hp : O.valuation p < 1)
include T hp
theorem pull_sector [NeZero p] (h : N.Contract S) :
    Sector N p (S.signs N.char) (fun z => N.f.unitary (S.A z)) := by
  have g := degree_one N.f
  have l := g.pull S
  rw [mul_one] at l
  refine ⟨l,fun _ hx => N.integral T.two (linear_rat _ S.period hx),?_,?_,
    S.signs_even,S.signs_unit O⟩
  · intro v hv x hx
    have ax := linear_rat _ S.period hx
    have a := ((h v hv).error T ax).trans_lt hp
    have b := val_lt_mul (gauge_strict S T h hp hv hx) (N.integral T.two ax)
    have e := g.D_pull S v x
    rw [mul_one] at e
    rw [δ,e]
    unfold d at a
    convert O.valuation.map_add_lt a b using 2
    ring
  · intro m z
    rw [map_add,S.onPeriod_eq,N.f.unitary_period,signs,← S.phase_scale,S.onPeriod_eq]

theorem power_sector (odd : Odd p) :
    ∃ m : M, (∀ b, S.signs N.char b = L.χ N.char b ^ p * phase (L.ι b) (L.ι m)) ∧
      Sector N p (S.signs N.char)
      (fun z => shift 1 (half (L.ι m)) N.f.unitary z ^ p) := by
  obtain ⟨m,e⟩ := S.sign_ratio N.char
  let a := half (L.ι m)
  have ha := L.rational_half (L.rational_period m)
  let F := shift 1 a N.f.unitary
  have g := (degree_one N.f).shifted a
  have b : L.Bounded O F := Bounded.shifted (fun _ hx => N.integral T.two hx) ha 1
  have l := g.pow p
  rw [one_mul] at l
  refine ⟨m,e,l,fun x hx => by rw [map_pow]; exact pow_le_one₀ zero_le (b x hx),
    ?_,?_,S.signs_even,S.signs_unit O⟩
  · intro v hv x hx
    have u := hv.G_tor T ha (L.half_period m)
    rw [Nat.cast_ofNat,T.two,one_mul] at u
    have s := hv.shifted T hx ha u
    have d := δ_pow g N p v x
    rw [one_mul] at d
    rw [d]
    exact val_lt_mul (val_lt_mul hp (by rw [map_pow]; exact pow_le_one₀ zero_le (b x hx))) s
  · intro i z
    have h : phase (L.ι i) (L.ι m) ^ p = phase (L.ι i) (L.ι m) := by
      obtain ⟨r,hr⟩ := odd
      rw [hr,pow_succ,pow_mul,sq,← phase_add',phase_even,one_pow,one_mul]
    rw [N.shift_law,signs,e,sq,← phase_add',twice_half,mul_pow,h,mul_pow,mul_pow]
    ring
end Similitude

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.power_sector
