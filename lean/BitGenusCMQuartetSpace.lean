module

public import BitGenusCMThetaCurve

@[expose] public section

/-! The sixteen-dimensional ambient space contains every balanced
quartet of translates. -/
noncomputable section
namespace BitGenusCM.Periods
open Module BitGenusCM.Projective Normalized
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
variable {M : Type} [AddCommGroup M] {L : Periods M}
variable {O : ValuationSubring ℂ} {N : L.Normalized O}

namespace Normalized
def four (N : L.Normalized O) (a b c d x : Q L) : κ O :=
  N.valQ (x-a) * N.valQ (x-b) * N.valQ (x-c) * N.valQ (x-d)

variable (T : N.Frame)
include T

theorem Frame.balanced (a b c d : Q L) (e : a+b+c+d = 0) :
    Rep N.coord 1 (N.four a b c d) := by
  have ha := (L.rational.neg_mem a.property)
  have hb := (L.rational.neg_mem b.property)
  have hc := (L.rational.neg_mem c.property)
  have hd := (L.rational.neg_mem d.property)
  have sum : a.val+b.val+c.val+d.val = 0 := congrArg (fun t : Q L => t.val) e
  have eq : -a.val + -b.val + (-c.val + -d.val) = 0 := by
    rw [← neg_add,← neg_add,← neg_add,← add_assoc,sum,neg_zero]
  have h := ((N.twisted T.two ha hb).mul (N.twisted T.two hc hd)).level eq
  convert T.linear4 h using 1
  funext x
  let A := N.f.unitary
  have u : N.twin (-a.val) (-b.val) x.val * N.twin (-c.val) (-d.val) x.val =
      A (x.val-a.val) * A (x.val-b.val) * A (x.val-c.val) * A (x.val-d.val) := by
    have r : phase (-a.val) (-x.val) * phase (-b.val) (-x.val) *
        (phase (-c.val) (-x.val) * phase (-d.val) (-x.val)) = 1 := by
      rw [← phase_add,← phase_add,← phase_add,eq,phase_zero]
    simp only [twin,shift,pow_one,A,sub_eq_add_neg]
    linear_combination (N.f.unitary (x.val + -a.val) * N.f.unitary (x.val + -b.val) *
      N.f.unitary (x.val + -c.val) * N.f.unitary (x.val + -d.val)) * r
  have v (y : Q L) := N.integral T.two (L.rational.sub_mem x.property y.property)
  unfold Periods.image
  simp only [u,A]
  rw [red_mul (val_mul (val_mul (v a) (v b)) (v c)) (v d),
    red_mul (val_mul (v a) (v b)) (v c),red_mul (v a) (v b)]
  rfl

theorem Frame.sixteen :
    Module.Finite (κ O) (Hilbert.space N.coord 1) ∧
    finrank (κ O) (Hilbert.space N.coord 1) ≤ 16 := by
  let W := Hilbert.space N.coord 1
  have bound (n m : ℕ) (r : Model.Rank N.coord n m) : m ≤ 256*(n+1)^2 := by
    have h := Model.Rank.increase T.model T.domain r (Nat.le_succ _)
    exact T.upper (by omega) h
  let : Module.Finite (κ O) W := Hilbert.finite_space bound 1
  let B := Module.finBasis (κ O) W
  have li := B.linearIndependent.map' W.subtype (Submodule.ker_subtype _)
  have grade (i) : L.Grade O (2^2) (W.subtype (B i)) := by
    obtain ⟨P,h,v⟩ := (show Rep N.coord 1 (B i).val from (B i).property)
    rw [Submodule.subtype_apply,funext v]
    exact T.grade_form h
  have e : O.valuation ((2:ℕ):ℂ) = 1 := by simpa using T.two
  have q := grade_bound T (by decide : Even 2) e grade li
  rw [Fintype.card_fin] at q
  exact ⟨inferInstance,q⟩

end Normalized
end BitGenusCM.Periods
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.balanced
