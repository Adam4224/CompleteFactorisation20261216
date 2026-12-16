module

public import LPPGeometryTransfer
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-! Astra 6.2. Rational point parity for an odd quintic. -/
noncomputable section
open scoped Polynomial
namespace BitGenusPlaneParity
open Polynomial CantorPointCountField CantorPointCountBase CantorPointCountFibres

private theorem parity {α : Type*} [Fintype α] (σ : α → α)
    (inv : Function.Involutive σ) : Nat.card α ≡ Nat.card {x : α // σ x = x} [MOD 2] := by
  classical
  let F : Function.End α := σ
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h : F ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    funext x
    exact inv x
  change Nat.card α ≡ Nat.card (Function.fixedPoints F) [MOD 2]
  simpa only [Nat.card_eq_fintype_card] using Equiv.Perm.card_fixedPoints_modEq h

private theorem eq_zero_of_neg {K : Type*} [Field K] (two : (2:K) ≠ 0) {x : K}
    (hx : -x = x) : x = 0 := by
  have h : (2:K)*x = 0 := by linear_combination -hx
  exact (mul_eq_zero.mp h).resolve_left two

private def flipY {K : Type*} [Field K] (f : K[X]) (P : AffinePoint f) : AffinePoint f :=
  ⟨(P.1.1,-P.1.2), by simpa using P.2⟩

private def rootsWithSign {K : Type*} [Field K] (f : K[X])
    (odd : ∀ x : K, f.eval (-x) = -f.eval x) (r : {x : K // f.eval x = 0}) :
    {x : K // f.eval x = 0} := ⟨-r.1,by rw [odd,r.2,neg_zero]⟩

private def branchEquiv {K : Type*} [Field K] (f : K[X]) (two : (2:K) ≠ 0) :
    {P : AffinePoint f // flipY f P = P} ≃ {x : K // f.eval x = 0} where
  toFun P := ⟨P.1.1.1,by
    have z : P.1.1.2 = 0 := eq_zero_of_neg two
      (congrArg (fun Q : AffinePoint f => Q.1.2) P.2)
    simpa [z] using P.1.2.symm⟩
  invFun r := ⟨⟨(r.1,0),by simpa using r.2.symm⟩,by apply Subtype.ext; simp [flipY]⟩
  left_inv P := by
    have z : P.1.1.2 = 0 := eq_zero_of_neg two
      (congrArg (fun Q : AffinePoint f => Q.1.2) P.2)
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl z.symm
  right_inv _ := rfl

theorem even_projective {p : ℕ} [Fact p.Prime] [NeZero p] (f : (Base p)[X])
    (two : (2:Base p) ≠ 0) (odd : ∀ x : Base p, f.eval (-x) = -f.eval x) :
    Even (projectiveCountOne f) := by
  classical
  have odd0 : f.eval 0 = 0 := eq_zero_of_neg two (by simpa using (odd 0).symm)
  let R := {x : Base p // f.eval x = 0}
  have br : Nat.card (AffinePoint f) ≡ Nat.card R [MOD 2] := by
    rw [← Nat.card_congr (branchEquiv f two)]
    exact parity (flipY f) fun P => by apply Subtype.ext; simp [flipY]
  have one : Nat.card {r : R // rootsWithSign f odd r = r} = 1 := by
    let r0 : R := ⟨0,odd0⟩
    let rr : {r : R // rootsWithSign f odd r = r} := ⟨r0,Subtype.ext (by simp [r0,rootsWithSign])⟩
    letI : Unique {r : R // rootsWithSign f odd r = r} :=
      ⟨⟨rr⟩, fun q => Subtype.ext (Subtype.ext (eq_zero_of_neg two (congrArg Subtype.val q.2)))⟩
    exact Nat.card_unique
  have ro := parity (rootsWithSign f odd) (fun r => Subtype.ext (by simp [rootsWithSign]))
  rw [one] at ro
  have total := br.trans ro
  rw [Nat.ModEq, show 1%2=1 by decide] at total
  unfold projectiveCountOne
  rw [Nat.even_iff]
  omega

end BitGenusPlaneParity
