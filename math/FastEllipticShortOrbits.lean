module

public import FastEllipticModelFibres
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Astra 6.2. Short Weierstrass models over a finite field carry the
unit-scaling action. The orbit weights use the field's own automorphisms. -/

noncomputable section

namespace FastEllipticShortOrbits
open GuardedEllipticTrial GuardedEllipticArithmetic FastEllipticModelFibres
open WeierstrassCurve.Affine
open scoped Classical BigOperators

variable {K : Type*} [Field K] [Finite K]

def scale (u : Kˣ) (ab : K × K) : K × K :=
  ((u:K)^4 * ab.1, (u:K)^6 * ab.2)

theorem oneScale (ab : K × K) : scale (1:Kˣ) ab = ab := by
  ext <;> simp [scale]

theorem mulScale (u v : Kˣ) (ab : K × K) :
    scale (u*v) ab = scale u (scale v ab) := by
  ext <;> simp only [scale, Units.val_mul] <;> ring

theorem scaleDiscriminant (u : Kˣ) (ab : K × K) :
    (model (scale u ab).1 (scale u ab).2).Δ = (u:K)^12*(model ab.1 ab.2).Δ := by
  simp only [scale,model,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

def scaleAffine (u : Kˣ) (ab : K × K) :
    AffineLocus (model ab.1 ab.2) →
    AffineLocus (model (scale u ab).1 (scale u ab).2) := by
  intro xy
  refine ⟨((u:K)^2 * xy.1.1, (u:K)^3 * xy.1.2),?_⟩
  have eq := (modelEquation ab.1 ab.2 xy.1.1 xy.1.2).mp xy.2
  rw [modelEquation]
  change ((u:K)^3*xy.1.2)^2 =
    ((u:K)^2*xy.1.1)^3 + (u:K)^4*ab.1*((u:K)^2*xy.1.1) + (u:K)^6*ab.2
  linear_combination (u:K)^6 * eq

theorem unscaleEquation (u : Kˣ) (ab : K × K)
    (xy : AffineLocus (model (scale u ab).1 (scale u ab).2)) :
    (model ab.1 ab.2).toAffine.Equation
      ((↑(u⁻¹) : K)^2*xy.1.1) ((↑(u⁻¹) : K)^3*xy.1.2) := by
  have h := (scaleAffine u⁻¹ (scale u ab) xy).2
  have cancel : scale u⁻¹ (scale u ab) = ab := by rw [← mulScale]; simp [oneScale]
  change (model (scale u⁻¹ (scale u ab)).1 (scale u⁻¹ (scale u ab)).2).toAffine.Equation
      ((↑(u⁻¹) : K)^2*xy.1.1) ((↑(u⁻¹) : K)^3*xy.1.2) at h
  rwa [cancel] at h

def scaleAffineEquiv (u : Kˣ) (ab : K × K) :
    AffineLocus (model ab.1 ab.2) ≃ AffineLocus (model (scale u ab).1 (scale u ab).2) where
  toFun := scaleAffine u ab
  invFun xy := ⟨((↑(u⁻¹) : K)^2*xy.1.1,(↑(u⁻¹) : K)^3*xy.1.2),unscaleEquation u ab xy⟩
  left_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · change (↑(u⁻¹) : K)^2*((u:K)^2*xy.1.1) = xy.1.1
      rw [← mul_assoc,← mul_pow,← Units.val_mul]
      simp
    · change (↑(u⁻¹) : K)^3*((u:K)^3*xy.1.2) = xy.1.2
      rw [← mul_assoc,← mul_pow,← Units.val_mul]
      simp
  right_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · change (u:K)^2*((↑(u⁻¹) : K)^2*xy.1.1) = xy.1.1
      rw [← mul_assoc,← mul_pow,← Units.val_mul]
      simp
    · change (u:K)^3*((↑(u⁻¹) : K)^3*xy.1.2) = xy.1.2
      rw [← mul_assoc,← mul_pow,← Units.val_mul]
      simp

theorem scaleNonsingular (u : Kˣ) (ab : K × K) (h : (model ab.1 ab.2).Δ ≠ 0) :
    (model (scale u ab).1 (scale u ab).2).Δ ≠ 0 := by
  rw [scaleDiscriminant]
  exact mul_ne_zero (pow_ne_zero _ u.ne_zero) h

theorem scaleOrder (u : Kˣ) (ab : K × K) (h : (model ab.1 ab.2).Δ ≠ 0) :
    Nat.card (model (scale u ab).1 (scale u ab).2).toAffine.Point =
    Nat.card (model ab.1 ab.2).toAffine.Point := by
  have a := Nat.card_congr (pointEquiv (model ab.1 ab.2) h)
  have b := Nat.card_congr (pointEquiv _ (scaleNonsingular u ab h))
  have eq := Nat.card_congr (Equiv.sumCongr (Equiv.refl Unit) (scaleAffineEquiv u ab))
  exact b.trans (eq.symm.trans a.symm)

instance scaleAction (P : ℕ → Prop) : MulAction Kˣ (Coefficients K P) where
  smul u ab := ⟨scale u ab.1,scaleNonsingular u ab.1 ab.2.1,
    scaleOrder u ab.1 ab.2.1 ▸ ab.2.2⟩
  one_smul ab := Subtype.ext (oneScale ab.1)
  mul_smul u v ab := Subtype.ext (mulScale u v ab.1)

theorem smulCoefficients (P : ℕ → Prop) (u : Kˣ) (ab : Coefficients K P) :
    (u • ab).1 = scale u ab.1 := rfl

theorem variableShort (a b : K) (C : WeierstrassCurve.VariableChange K) :
    C.r = 0 → C.s = 0 → C.t = 0 →
    C • model a b =
      model (scale C.u⁻¹ (a,b)).1 (scale C.u⁻¹ (a,b)).2 := by
  intro hr hs ht
  ext <;> simp [WeierstrassCurve.variableChange_def,hr,hs,ht,model,scale]

/-- In characteristic greater than three every admissible rational
short-to-short change is a rational scaling. -/
theorem shortVariableChange {a b a' b' : K} (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    (C : WeierstrassCurve.VariableChange K)
    (eq : C • model a b = model a' b') :
    C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ (a',b') = scale C.u⁻¹ (a,b) := by
  have un : (↑(C.u⁻¹):K) ≠ 0 := Units.ne_zero _
  have hs := congrArg WeierstrassCurve.a₁ eq
  simp only [model,WeierstrassCurve.variableChange_a₁,zero_add] at hs
  have s0 : C.s = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left un)).resolve_left two
  have ht := congrArg WeierstrassCurve.a₃ eq
  simp only [model,WeierstrassCurve.variableChange_a₃,mul_zero,add_zero,zero_add] at ht
  have t0 : C.t = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ un))).resolve_left two
  have hr := congrArg WeierstrassCurve.a₂ eq
  simp only [model,WeierstrassCurve.variableChange_a₂,s0,zero_mul,sub_zero,zero_add,
    zero_pow (by decide : (2:ℕ) ≠ 0)] at hr
  have r0 : C.r = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ un))).resolve_left three
  have e := (variableShort a b C r0 s0 t0).symm.trans eq
  exact ⟨r0,s0,t0,Prod.ext (congrArg WeierstrassCurve.a₄ e).symm
    (congrArg WeierstrassCurve.a₆ e).symm⟩

theorem shortDiscriminant (a b : K) :
    (model a b).Δ = -16*(4*a^3+27*b^2) := by
  simp only [model,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem shortNonsingularIff (two : (2:K) ≠ 0) (a b : K) :
    (model a b).Δ ≠ 0 ↔ 4*a^3+27*b^2 ≠ 0 := by
  rw [shortDiscriminant]
  have c : (-16:K) ≠ 0 := by
    convert neg_ne_zero.mpr (pow_ne_zero 4 two) using 1
    ring
  constructor
  · intro h hz
    exact h (by rw [hz,mul_zero])
  · exact mul_ne_zero c

theorem shortCharacteristics (p : ℕ) (p3 : 3<p) :
    (2:ZMod p) ≠ 0 ∧ (3:ZMod p) ≠ 0 := by
  have small {n : ℕ} (n0 : 0<n) (np : n<p) : (n : ZMod p) ≠ 0 := by
    intro e
    exact (not_le_of_gt np) (Nat.le_of_dvd n0 ((ZMod.natCast_eq_zero_iff n p).mp e))
  constructor
  · exact small (n := 2) (by decide) ((by decide : 2<3).trans p3)
  · exact small (n := 3) (by decide) p3

theorem rawNonsingularAtPrime (p : ℕ) [Fact p.Prime] (p3 : 3<p) (t : Draw (ZMod p)) :
    t.curve.Δ ≠ 0 ↔ 4*t.A^3+27*t.B^2 ≠ 0 :=
  shortNonsingularIff (shortCharacteristics p p3).1 t.A t.B

theorem isShortChange {a b a' b' : K} (two : (2:K) ≠ 0) (three : (3:K) ≠ 0) :
    (∃ C : WeierstrassCurve.VariableChange K,
      C • model a b = model a' b') ↔
    ∃ u : Kˣ, scale u (a,b) = (a',b') := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C.u⁻¹,(shortVariableChange two three C h).2.2.2.symm⟩
  · rintro ⟨u,h⟩
    refine ⟨⟨u⁻¹,0,0,0⟩,?_⟩
    rw [variableShort _ _ (⟨u⁻¹,0,0,0⟩ : WeierstrassCurve.VariableChange K) rfl rfl rfl]
    simp only [inv_inv,h]

/-- Completing the square and then translating the abscissa puts a
general Weierstrass equation in the short family. -/
theorem shortRepresentative (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    (W : WeierstrassCurve K) :
    ∃ (a b : K) (C : WeierstrassCurve.VariableChange K),
      C • W = model a b := by
  let s := -W.a₁/2
  let r := (s*W.a₁+s^2-W.a₂)/3
  let t := -(W.a₃+r*W.a₁)/2
  let C : WeierstrassCurve.VariableChange K := ⟨1,r,s,t⟩
  have se : W.a₁+2*s = 0 := by
    dsimp [s]
    field_simp [two] <;> ring
  have re : W.a₂-s*W.a₁+3*r-s^2 = 0 := by
    dsimp only [r]
    field_simp [three] <;> ring
  have te : W.a₃+r*W.a₁+2*t = 0 := by
    dsimp only [t]
    field_simp [two] <;> ring
  refine ⟨(C • W).a₄,(C • W).a₆,C,?_⟩
  ext
  · simp [WeierstrassCurve.variableChange_def,model,C,se]
  · simp [WeierstrassCurve.variableChange_def,model,C,re]
  · simp [WeierstrassCurve.variableChange_def,model,C,te]
  · rfl
  · rfl

abbrev Classes (K : Type*) [Field K] [Finite K] (P : ℕ → Prop) :=
  MulAction.orbitRel.Quotient Kˣ (Coefficients K P)

def classOf {P : ℕ → Prop} (ab : Coefficients K P) : Classes K P := Quotient.mk'' ab

def representative {P : ℕ → Prop} (c : Classes K P) : Coefficients K P := Quotient.out c

abbrev Fibre {P : ℕ → Prop} (c : Classes K P) :=
  {ab : Coefficients K P // classOf ab = c}

abbrev order {P : ℕ → Prop} (c : Classes K P) : ℕ :=
  Nat.card (model (representative c).1.1 (representative c).1.2).toAffine.Point

abbrev Auto {P : ℕ → Prop} (c : Classes K P) :=
  MulAction.stabilizer Kˣ (representative c)

/-- The coefficient stabilizer counts rational admissible changes, including
all extra automorphisms when one coefficient is zero. -/
def automorphismEquiv {P : ℕ → Prop} (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    (c : Classes K P) :
    Auto c ≃ {C : WeierstrassCurve.VariableChange K //
      C • model (representative c).1.1 (representative c).1.2 =
        model (representative c).1.1 (representative c).1.2} where
  toFun u := by
    refine ⟨⟨u.1⁻¹,0,0,0⟩,?_⟩
    have hu : scale u.1 (representative c).1 = (representative c).1 :=
      congrArg Subtype.val u.2
    rw [variableShort _ _ (⟨u.1⁻¹,0,0,0⟩ : WeierstrassCurve.VariableChange K) rfl rfl rfl]
    simp only [inv_inv,Prod.mk.eta,hu]
  invFun C := by
    refine ⟨C.1.u⁻¹,?_⟩
    apply Subtype.ext
    exact (shortVariableChange two three C.1 C.2).2.2.2.symm
  left_inv u := by apply Subtype.ext; simp
  right_inv C := by
    obtain ⟨hr,hs,ht,_⟩ := shortVariableChange two three C.1 C.2
    apply Subtype.ext
    ext <;> simp [hr,hs,ht]

instance finiteClasses (P : ℕ → Prop) : Finite (Classes K P) := by
  apply Finite.of_surjective (classOf (P := P))
  intro c
  refine ⟨representative c, ?_⟩
  simpa only [classOf, representative] using! Quotient.out_eq' c

noncomputable scoped instance classesFintype (P : ℕ → Prop) : Fintype (Classes K P) :=
  Fintype.ofFinite _

instance finiteFibre {P : ℕ → Prop} (c : Classes K P) : Finite (Fibre c) :=
  Finite.of_injective Subtype.val Subtype.val_injective

def fibreOrbit {P : ℕ → Prop} (c : Classes K P) :
    Fibre c ≃ MulAction.orbit Kˣ (representative c) := by
  apply Equiv.subtypeEquivRight
  intro ab
  unfold representative
  rw [← MulAction.orbitRel.Quotient.orbit_eq_orbit_out c Quotient.out_eq']
  exact MulAction.orbitRel.Quotient.mem_orbit.symm

theorem orbitOrder {P : ℕ → Prop} {c : Classes K P} (ab : Fibre c) :
    Nat.card (model ab.1.1.1 ab.1.1.2).toAffine.Point = order c := by
  obtain ⟨u,hu⟩ := MulAction.mem_orbit_iff.mp (fibreOrbit c ab).2
  change u • representative c = ab.1 at hu
  have e := congrArg Subtype.val hu
  rw [smulCoefficients] at e
  rw [← e]
  exact scaleOrder u (representative c).1 (representative c).2.1

theorem orbitSize (p : ℕ) [Fact p.Prime] {P : ℕ → Prop} (c : Classes (ZMod p) P) :
    Nat.card (Fibre c) * Nat.card (Auto c) = p-1 := by
  rw [Nat.card_congr (fibreOrbit c),← Nat.card_prod]
  rw [Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ZMod p)ˣ (representative c)),
    Nat.card_eq_fintype_card,ZMod.card_units]

private def reindex (P : ℕ → Prop) :
    (Σ ab : Coefficients K P, AffineLocus (model ab.1.1 ab.1.2)) ≃
    (Σ c : Classes K P, Σ ab : Fibre c, AffineLocus (model ab.1.1.1 ab.1.1.2)) where
  toFun v := ⟨classOf v.1,⟨⟨v.1,rfl⟩,v.2⟩⟩
  invFun v := ⟨v.2.1.1,v.2.2⟩
  left_inv v := by cases v; rfl
  right_inv v := by
    obtain ⟨c,⟨⟨ab,h⟩,xy⟩⟩ := v
    subst c
    rfl

theorem rawByOrbits (P : ℕ → Prop) :
    Nat.card (Raw K P) = ∑ c : Classes K P, Nat.card (Fibre c)*(order c-1) := by
  letI := Fintype.ofFinite K
  letI : Fintype (Raw K P) := Fintype.ofFinite _
  letI (c : Classes K P) : Fintype (Fibre c) := Fintype.ofFinite _
  have eq := Nat.card_congr ((rawEquiv (K := K) P).trans (reindex P))
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma] at eq
  rw [Nat.card_eq_fintype_card,eq]
  apply Finset.sum_congr rfl
  intro c _
  calc
    _ = ∑ ab : Fibre c, (order c - 1) := by
      apply Finset.sum_congr rfl
      intro ab _
      rw [← Nat.card_eq_fintype_card,cardAffine _ ab.1.2.1,orbitOrder ab]
    _ = _ := by
      rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Nat.card_eq_fintype_card]

#print axioms rawNonsingularAtPrime
#print axioms isShortChange
#print axioms shortRepresentative
#print axioms automorphismEquiv
#print axioms rawByOrbits
#print axioms orbitSize
#print axioms scaleAffineEquiv
#print axioms scaleOrder
#print axioms shortVariableChange
end FastEllipticShortOrbits
