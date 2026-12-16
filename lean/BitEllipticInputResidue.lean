module

public import BitEllipticInputHasse
public import EllipticTraceHasseInvariant
public import EllipticSecondarySmall
public import EllipticSeparableOrdinaryMass

@[expose] public section

/-! Astra 6.2. Ordinary trace existence reduces to the image of a
single explicit coefficient polynomial on the nonsingular short models. -/

noncomputable section
namespace BitEllipticInputResidue
open FastEllipticPublished FastEllipticShortOrbits EllipticTraceExceptions
open EllipticOrdinaryTarget GuardedEllipticArithmetic EllipticSeparableOrdinaryMass

private theorem central_trace {p m : ℕ} (central : centred p m) : |(trace p m:ℝ)| < Real.sqrt p := by
  have castTrace : (trace p m:ℝ) = (p:ℝ)+1-m := by push_cast [trace]; rfl
  rw [castTrace,abs_lt]
  exact ⟨by linarith only [central.2],by linarith only [central.1]⟩

private theorem residue_unique {p : ℕ} (p9 : 9 < p) {s t : ℤ}
    (outer : |(s:ℝ)| ≤ 2*Real.sqrt p) (inner : |(t:ℝ)| < Real.sqrt p)
    (same : (s:ZMod p) = (t:ZMod p)) : s=t := by
  have pR : (9:ℝ) < p := by exact_mod_cast p9
  have sq := Real.sq_sqrt (Nat.cast_nonneg p : (0:ℝ) ≤ p)
  have root3 : (3:ℝ) < Real.sqrt p := by
    by_contra h
    have le : Real.sqrt p ≤ 3 := le_of_not_gt h
    have s := mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg (p:ℝ))
    nlinarith only [sq,pR,s,le]
  have rise : 3*Real.sqrt p < (p:ℝ) := by
    nlinarith only [mul_lt_mul_of_pos_right root3 (show 0 < Real.sqrt (p:ℝ) by linarith),sq]
  have small : |((t-s:ℤ):ℝ)| < p := by
    push_cast
    exact (abs_sub _ _).trans_lt (by linarith only [inner,outer,rise])
  have dvd : (p:ℤ) ∣ t-s := (ZMod.intCast_eq_intCast_iff_dvd_sub s t p).mp same
  by_contra ne
  have nonzero : t-s ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have height := Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) (show p ∣ (t-s).natAbs by
    simpa using Int.natAbs_dvd_natAbs.mpr dvd)
  have heightR : (p:ℝ) ≤ ((t-s).natAbs:ℝ) := by exact_mod_cast height
  rw [Nat.cast_natAbs,Int.cast_abs] at heightR
  exact (not_le_of_gt small) heightR

theorem model_of_residue {p m : ℕ} [Fact p.Prime] (p9 : 9 < p) (central : centred p m)
    (a b : ZMod p) (smooth : (model a b).Δ ≠ 0)
    (residue : EllipticTraceHasseInvariant.invariant a b = (trace p m:ZMod p)) :
    Nonempty (EllipticOrdinaryLocalMass.Curves p m) := by
  have p3 : 3 < p := by omega
  have real := BitEllipticInputHasse.trace_bound smooth p3
  have modp := (EllipticTraceHasseInvariant.trace_mod p3 a b smooth).trans residue
  have exactTrace := residue_unique p9 real (central_trace central) modp
  have order := (traceInjective p) exactTrace
  exact ⟨classOf ⟨(a,b),smooth,Finset.mem_singleton.mpr order⟩⟩

private theorem model_of_count {p m : ℕ} [Fact p.Prime] (a b : ZMod p)
    (smooth : (model a b).Δ ≠ 0) (count : EllipticSecondarySmall.count a b + 1 = m) :
    Nonempty (EllipticOrdinaryLocalMass.Curves p m) :=
  ⟨classOf ⟨(a,b),smooth,Finset.mem_singleton.mpr ((EllipticSecondarySmall.order a b smooth).trans count)⟩⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem small_five (m : ℕ) (central : centred 5 m) :
    Nonempty (EllipticOrdinaryLocalMass.Curves 5 m) := by
  have root : Real.sqrt (5:ℝ) < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have lower : (3:ℝ) < m := by have h := central.1; norm_num at h; linarith
  have upper : (m:ℝ) < 9 := by have h := central.2; norm_num at h; linarith
  have l : 3 < m := by exact_mod_cast lower
  have u : m < 9 := by exact_mod_cast upper
  interval_cases m
  · exact model_of_count (p := 5) 1 0 (by decide) (by decide)
  · exact model_of_count (p := 5) 3 2 (by decide) (by decide)
  · exact model_of_count (p := 5) 0 1 (by decide) (by decide)
  · exact model_of_count (p := 5) 2 1 (by decide) (by decide)
  · exact model_of_count (p := 5) 4 0 (by decide) (by decide)

private theorem small_seven (m : ℕ) (central : centred 7 m) :
    Nonempty (EllipticOrdinaryLocalMass.Curves 7 m) := by
  have root : Real.sqrt (7:ℝ) < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have lower : (5:ℝ) < m := by have h := central.1; norm_num at h; linarith
  have upper : (m:ℝ) < 11 := by have h := central.2; norm_num at h; linarith
  have l : 5 < m := by exact_mod_cast lower
  have u : m < 11 := by exact_mod_cast upper
  interval_cases m
  · exact model_of_count (p := 7) 1 3 (by decide) (by decide)
  · exact model_of_count (p := 7) 0 5 (by decide) (by decide)
  · exact model_of_count (p := 7) 1 0 (by decide) (by decide)
  · exact model_of_count (p := 7) 0 2 (by decide) (by decide)
  · exact model_of_count (p := 7) 1 4 (by decide) (by decide)

/-- The precise finite-field image assertion required for large primes. -/
def ResidueExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 9 < p → ∀ m : ℕ, centred p m → ordinaryTrace p m →
    ∃ a b : ZMod p, (model a b).Δ ≠ 0 ∧ EllipticTraceHasseInvariant.invariant a b = (trace p m:ZMod p)

theorem fromResidue (source : ResidueExistence) : TraceExistence := by
  intro p hp p3 m central ordinary
  by_cases p9 : 9 < p
  · obtain ⟨a,b,smooth,value⟩ := source p p9 m central ordinary
    exact model_of_residue p9 central a b smooth value
  · have small : p=5 ∨ p=7 := by
      have pr : p.Prime := Fact.out
      have top : p ≤ 9 := by omega
      interval_cases p
      · exact False.elim ((by decide : ¬Nat.Prime 4) pr)
      · exact Or.inl rfl
      · exact False.elim ((by decide : ¬Nat.Prime 6) pr)
      · exact Or.inr rfl
      · exact False.elim ((by decide : ¬Nat.Prime 8) pr)
      · exact False.elim ((by decide : ¬Nat.Prime 9) pr)
    rcases small with rfl | rfl
    · exact small_five m central
    · exact small_seven m central

theorem residue_iff : ResidueExistence ↔ TraceExistence := by
  refine ⟨fromResidue,?_⟩
  intro source p hp p9 m central ordinary
  have p3 : 3 < p := by omega
  obtain ⟨c⟩ := source p p3 m central ordinary
  let ab := representative c
  refine ⟨ab.1.1,ab.1.2,ab.2.1,?_⟩
  have cardinal : Nat.card (model ab.1.1 ab.1.2).toAffine.Point = m :=
    Finset.mem_singleton.mp ab.2.2
  rw [←EllipticTraceHasseInvariant.trace_mod p3 ab.1.1 ab.1.2 ab.2.1,cardinal]

end BitEllipticInputResidue

set_option linter.hashCommand false in
#print axioms BitEllipticInputResidue.fromResidue
set_option linter.hashCommand false in
#print axioms BitEllipticInputResidue.residue_iff
