module

public import GuardedCantorAffine

@[expose] public section

/-! Astra 6.2. The raw quintic and its monic coordinate change
have the same class-group order. -/
noncomputable section
namespace GuardedCantorScaleClasses
open Polynomial GuardedCantorStep GuardedCantorSetup GuardedCantorAffine
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {p : ℕ} [NeZero p] [Fact p.Prime] [Fact (1<p)]

def scaledReduced (A : ZMod p) (u : IsUnit A) (f : (ZMod p)[X]) (z : Reduced f) :
    Reduced (scaled A 4 f) :=
  ⟨⟨scaled A z.1.u.natDegree z.1.u,scaled A 2 z.1.v⟩,
    ⟨scaledMonic u z.2.1.1,scaledDivisor f z.1.u z.1.v (z.2.2.1.trans (by decide)) z.2.1.2⟩,
    ⟨(scaledDegree u _ _).trans_le z.2.2.1,scaledStrict u _ _ _ _ z.2.2.2⟩⟩

theorem pairEq {a b : Pair (ZMod p)} (u : a.u=b.u) (v : a.v=b.v) : a=b := by
  cases a
  cases b
  simp_all

theorem doubleScale (A : ZMod p) (u : IsUnit A) (f : (ZMod p)[X]) (z : Reduced f) :
    (scaledReduced A⁻¹ (invUnit u) (scaled A 4 f) (scaledReduced A u f z)).val=z.val := by
  apply pairEq
  · change scaled A⁻¹ (scaled A z.1.u.natDegree z.1.u).natDegree
      (scaled A z.1.u.natDegree z.1.u)=z.1.u
    rw [scaledDegree u,scaledInverse u]
  · exact scaledInverse u 2 z.1.v

def reducedScaleEquivalence (A : ZMod p) (u : IsUnit A) (f : (ZMod p)[X]) :
    Reduced f≃Reduced (scaled A 4 f) :=
  Equiv.ofBijective (scaledReduced A u f) (by
    constructor
    · intro z w h
      apply Subtype.ext
      rw [←doubleScale A u f z,←doubleScale A u f w,h]
    · intro z
      let w := scaledReduced A⁻¹ (invUnit u) (scaled A 4 f) z
      have inverse := scaledInverse u 4 f
      have shift {P Q : (ZMod p)[X]} (eq : P=Q) (b : Pair (ZMod p))
          (hb : admissible P b ∧ b.reduced) : admissible Q b ∧ b.reduced := by
        cases eq
        exact hb
      have wgood : admissible f w.1 ∧ w.1.reduced := shift inverse w.1 w.2
      let w' : Reduced f := ⟨w.1,wgood⟩
      refine ⟨w',Subtype.ext ?_⟩
      have ai : (A⁻¹)⁻¹=A := ZMod.inv_eq_of_mul_eq_one p _ _ (ZMod.inv_mul_of_unit _ u)
      have ee := doubleScale A⁻¹ (invUnit u) (scaled A 4 f) z
      apply pairEq
      · have eu := congrArg Pair.u ee
        change scaled (A⁻¹)⁻¹ (scaled A⁻¹ z.1.u.natDegree z.1.u).natDegree
          (scaled A⁻¹ z.1.u.natDegree z.1.u)=z.1.u at eu
        rw [ai] at eu
        exact eu
      · have ev := congrArg Pair.v ee
        change scaled (A⁻¹)⁻¹ 2 (scaled A⁻¹ 2 z.1.v)=z.1.v at ev
        rw [ai] at ev
        exact ev)

theorem classScaleCard (A : ZMod p) (u : IsUnit A) (f : (ZMod p)[X])
    (fd : f.natDegree=5) (sq : Squarefree f) (odd : IsUnit (2:(ZMod p)[X]))
    [IsDedekindDomain (Affine f)] [IsDedekindDomain (Affine (scaled A 4 f))] :
    Nat.card (ClassGroup (Affine f))=Nat.card (ClassGroup (Affine (scaled A 4 f))) := by
  let raw := reducedClassEquivalence f fd sq odd
  let scaled' := reducedClassEquivalence (scaled A 4 f) ((scaledDegree u _ _).trans fd)
    (scaledSquarefree u _ sq) odd
  exact Nat.card_congr (raw.symm.trans ((reducedScaleEquivalence A u f).trans scaled'))

#print axioms reducedScaleEquivalence
#print axioms classScaleCard

end GuardedCantorScaleClasses
