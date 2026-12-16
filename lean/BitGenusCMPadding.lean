module

public import BitGenusCMWaveBound

@[expose] public section

/-! Pad an arbitrary even level with a section that is a unit at a specified point. -/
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

theorem bigger (two : O.valuation 2 = 1) (hn : Even n) :
    ∃ (k m : ℕ), k ≠ 0 ∧ Even k ∧ O.valuation k = 1 ∧ n + 2*m = k^2 := by
  let k := 2^(n+1)
  have hk : Even k := by unfold k; rw [pow_succ,mul_comm]; exact even_two_mul _
  have lo : n ≤ k^2 := by
    have a : n+1 < k := Nat.lt_two_pow_self
    exact le_trans (by omega : n ≤ k) (Nat.le_self_pow (by decide) k)
  have v : O.valuation k = 1 := by unfold k; rw [Nat.cast_pow,Nat.cast_ofNat,map_pow,two,one_pow]
  have e : Even (k^2) := by rw [sq]; exact hk.mul_right _
  obtain ⟨m,hm⟩ := e
  obtain ⟨r,hr⟩ := hn
  exact ⟨k,m-r,by unfold k; positivity,hk,v,by omega⟩

variable (h : N.Tests v μ) (T : N.Frame)
include h T
theorem Tests.padding (hx : x ∈ L.rational) (m : ℕ) :
    ∃ P, L.Level O (2*m) P ∧ O.valuation (P x) = 1 ∧ O.valuation (N.δ (2*m) P v x) ≤ μ := by
  obtain ⟨P,g,u⟩ := N.pair_at T.two T.good hx
  have a := h.square T (by decide : Even 2) (by simpa using T.two)
    (show L.Level O (2^2) (fun z => P z ^ 2) from g.pow 2) hx
  change O.valuation (N.δ (2*2) (fun z => P z ^ 2) v x) ≤ μ at a
  rw [δ_pow g.hol,map_mul,map_mul,Nat.cast_ofNat,T.two,map_pow,u,one_pow,one_mul,one_mul] at a
  refine ⟨_,g.pow m,by rw [map_pow,u,one_pow],?_⟩
  rw [δ_pow g.hol]
  exact val_mul' (val_mul (val_nat O m) (by rw [map_pow,u,one_pow])) a

theorem Tests.control (hn : Even n) (lev : L.Level O n F) (hx : x ∈ L.rational) :
    O.valuation (N.δ n F v x) ≤ μ := by
  obtain ⟨k,m,hk,ev,uk,e⟩ := bigger T.two hn
  let := NeZero.mk hk
  obtain ⟨P,g,u,d⟩ := h.padding T hx m
  have a (A) (ha : L.Level O (n+2*m) A) : O.valuation (N.δ (n+2*m) A v x) ≤ μ := by
    rw [e] at ha ⊢
    exact h.square T ev uk ha hx
  have b := O.valuation.map_sub_le (a _ (lev.mul g)) (val_mul' (lev.bound _ hx) d)
  rwa [δ_mul lev.hol g.hol,add_sub_cancel_right,map_mul,u,mul_one] at b

omit h in
theorem Tests.strict (hv : N.Tests v 1) (hn : Even n) (lev : L.Level O n F)
    (van : L.Vanishes O F) (hx : x ∈ L.rational) :
    O.valuation (N.δ n F v x) < 1 := by
  obtain ⟨k,m,hk,ev,uk,e⟩ := bigger T.two hn
  let := NeZero.mk hk
  obtain ⟨P,g,u,d⟩ := hv.padding T hx m
  have a (A) (ha : L.Level O (n+2*m) A) (hz : L.Vanishes O A) :
      O.valuation (N.δ (n+2*m) A v x) < 1 := by
    rw [e] at ha ⊢
    exact hv.square_lt T ev uk ha hz hx
  have b := O.valuation.map_sub_lt (a _ (lev.mul g)
    (fun z hz => val_lt_mul (van z hz) (g.bound z hz))) (val_lt_mul (van _ hx) d)
  rwa [δ_mul lev.hol g.hol,add_sub_cancel_right,map_mul,u,mul_one] at b

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Tests.strict
