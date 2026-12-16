module
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import DedekindZetaZeroFree.LFunctions.Dedekind.EulerProductRegrouping
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic
@[expose] public section

/-! Astra 6.2. Local Euler factors for the five fields of a biquadratic tower.
The decomposition and inertia subgroups encode both split and ramified primes. -/
namespace GenusBiquadraticEuler
open scoped BigOperators Pointwise

abbrev Labels := Fin 4
abbrev MembershipRow := Labels → Bool

def groupSize (r : MembershipRow) : ℕ := (Finset.univ.filter fun j => r j).card

def intersectionSize (r : MembershipRow) (j : Fin 3) : ℕ :=
  if r j.succ then 2 else 1

def admissible (d i : MembershipRow) : Prop :=
  d 0 = true ∧ i 0 = true ∧ (∀ j, i j = true → d j = true) ∧
  (groupSize d = 1 ∨ groupSize d = 2 ∨ groupSize d = 4) ∧
  (groupSize i = 1 ∨ groupSize i = 2 ∨ groupSize i = 4) ∧
  groupSize d ≤ 2 * groupSize i

instance (d i : MembershipRow) : Decidable (admissible d i) := by
  unfold admissible
  infer_instance

def topDegree (d i : MembershipRow) := groupSize d / groupSize i

def topCount (d : MembershipRow) := 4 / groupSize d

def middleDegree (d i : MembershipRow) (j : Fin 3) :=
  topDegree d i / (intersectionSize d j / intersectionSize i j)

def middleCount (d : MembershipRow) (j : Fin 3) :=
  2 / (groupSize d / intersectionSize d j)

def degreeCount (d i : MembershipRow) (f : ℕ) :=
  ∑ j : Fin 3, if middleDegree d i j = f then middleCount d j else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem profile : ∀ d i : MembershipRow, admissible d i →
    (topDegree d i = 1 ∨ topDegree d i = 2) ∧
    (∀ j, middleDegree d i j = 1 ∨ middleDegree d i j = 2) ∧
    degreeCount d i 1 = (if topDegree d i = 1 then topCount d else 0) + 2 ∧
    degreeCount d i 2 = (if topDegree d i = 2 then topCount d else 0) := by
  decide +kernel

def denominator {A : Type*} [CommRing A] (T : A) (f g : ℕ) := (1-T^f)^g

theorem denominator_identity {A : Type*} [CommRing A] (T : A)
    (d i : MembershipRow) (h : admissible d i) :
    denominator T (topDegree d i) (topCount d) * (1-T)^2 =
      ∏ j : Fin 3, denominator T (middleDegree d i j) (middleCount d j) := by
  obtain ⟨ht, hm, c₁, c₂⟩ := profile d i h
  have split (j : Fin 3) : denominator T (middleDegree d i j) (middleCount d j) =
      (1-T)^(if middleDegree d i j = 1 then middleCount d j else 0) *
      (1-T^2)^(if middleDegree d i j = 2 then middleCount d j else 0) := by
    rcases hm j with h₁ | h₂
    · simp [denominator,h₁]
    · simp [denominator,h₂]
  simp only [split,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  change _ = (1-T)^degreeCount d i 1 * (1-T^2)^degreeCount d i 2
  rw [c₁,c₂]
  rcases ht with h₁ | h₂
  · simp [denominator,h₁,pow_add]
  · simp [denominator,h₂,mul_comm]

section ResidueDegree

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]

open Ideal

/-- A residue Frobenius lifts to the decomposition group, so its order
divides two whenever the full Galois group has exponent two. -/
theorem residue_degree_le_two (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    [p.IsMaximal] [P.IsMaximal] [Finite (A ⧸ p)] [Finite (B ⧸ P)]
    (hG : ∀ g : G, g ^ 2 = 1) : P.inertiaDeg A ≤ 2 := by
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  letI : Field (B ⧸ P) := Ideal.Quotient.field P
  letI : Fintype (A ⧸ p) := Fintype.ofFinite _
  letI : Fintype (B ⧸ P) := Fintype.ofFinite _
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic (A ⧸ p) (B ⧸ P)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective G p P f
  have g₂ : g ^ 2 = 1 := Subtype.ext (hG g.val)
  have f₂ : f ^ 2 = 1 := by rw [← hg, ← map_pow, g₂, map_one]
  rw [Ideal.inertiaDeg_eq_of_isMaximal p P, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one f₂)

/-- The local inverse Euler factor arranged over the actual fibre of
prime ideals, with `T = (Norm p)^(-s)`. Using relative residue degree in
the exponent keeps the normalization uniform across the tower. -/
noncomputable def localDenominator {C : Type*} [CommRing C]
    (p : Ideal A) (B : Type*) [CommRing B] [Algebra A B]
    [Finite (p.primesOver B)] (T : C) : C := by
  letI : Fintype (p.primesOver B) := Fintype.ofFinite _
  exact ∏ P : p.primesOver B, (1 - T ^ P.val.inertiaDeg A)

include G in
theorem localDenominator_eq {C : Type*} [CommRing C]
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [Finite (p.primesOver B)] (T : C) :
    localDenominator p B T = denominator T (P.inertiaDeg A) (p.primesOver B).ncard := by
  classical
  letI : Fintype (p.primesOver B) := Fintype.ofFinite _
  unfold localDenominator denominator
  change (∏ Q : p.primesOver B, (1 - T ^ Q.val.inertiaDeg A)) = _
  have constant (Q : p.primesOver B) : Q.val.inertiaDeg A = P.inertiaDeg A := by
    letI : Q.val.IsPrime := Q.property.1
    letI : Q.val.LiesOver p := Q.property.2
    exact Ideal.inertiaDeg_eq_of_isGaloisGroup p Q.val P G
  simp only [constant, Finset.prod_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card]
  rfl

theorem group_degrees (p : Ideal A) (P : Ideal B) [p.IsPrime] [P.IsPrime] [P.LiesOver p]
    [Algebra.HasSeparableResidueFieldsAt A B p] :
    Nat.card (MulAction.stabilizer G P) = Nat.card (P.inertia G) * P.inertiaDeg A ∧
      (p.primesOver B).ncard * Nat.card (MulAction.stabilizer G P) = Nat.card G := by
  refine ⟨Ideal.card_stabilizer_eq_card_inertia_mul_finrank p P, ?_⟩
  rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank p P, ← mul_assoc]
  exact Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := G) p P

end ResidueDegree

section LabelledSubgroups

variable {G : Type*} [Group G] [Finite G]

noncomputable def row (e : Labels ≃ G) (D : Subgroup G) : MembershipRow :=
  fun j => @decide (e j ∈ D) (Classical.propDecidable _)

@[simp] theorem row_true (e : Labels ≃ G) (D : Subgroup G) (j : Labels) :
    row e D j = true ↔ e j ∈ D := by
  simp [row]

theorem row_card (e : Labels ≃ G) (D : Subgroup G) : groupSize (row e D) = Nat.card D := by
  classical
  let f : {j : Labels // row e D j = true} ≃ D := e.subtypeEquiv (row_true e D)
  rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem four_card (e : Labels ≃ G) : Nat.card G = 4 := by
  rw [← Nat.card_congr e, Nat.card_fin]

theorem row_admissible (e : Labels ≃ G) (identity : e 0 = 1) (D I : Subgroup G)
    (le : I ≤ D) (bound : Nat.card D ≤ 2 * Nat.card I) : admissible (row e D) (row e I) := by
  have card (H : Subgroup G) : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 := by
    have dvd := Subgroup.card_subgroup_dvd_card H
    rw [four_card e] at dvd
    have pos : 0 < Nat.card H := Nat.card_pos
    have max := Nat.le_of_dvd (by decide : 0<4) dvd
    interval_cases Nat.card H <;> simp_all
  refine ⟨(row_true e D 0).mpr (identity ▸ D.one_mem),
    (row_true e I 0).mpr (identity ▸ I.one_mem), ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (row_true e D j).mpr (le ((row_true e I j).mp hj))
  · simpa only [row_card] using card D
  · simpa only [row_card] using card I
  · simpa only [row_card] using bound

theorem intersection_card (e : Labels ≃ G) (identity : e 0 = 1)
    (D H : Subgroup G) (j : Fin 3) (hH : ∀ g : G, g ∈ H ↔ g = 1 ∨ g = e j.succ) :
    intersectionSize (row e D) j = Nat.card (D.subgroupOf H) := by
  classical
  let E : (D.subgroupOf H) ≃ (D ⊓ H : Subgroup G) :=
    { toFun := fun g => ⟨g.val.val, g.property, g.val.property⟩
      invFun := fun g => ⟨⟨g.val,g.property.2⟩,g.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E, ← row_card e]
  have inj : ∀ k : Labels, e k = 1 ↔ k = 0 := fun k => by
    rw [← identity, e.injective.eq_iff]
  have mem (k : Labels) : row e (D ⊓ H) k = true ↔
      k = 0 ∨ (k = j.succ ∧ e j.succ ∈ D) := by
    rw [row_true, Subgroup.mem_inf, hH, inj, e.injective.eq_iff]
    constructor
    · rintro ⟨hd, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, hd⟩
    · rintro (rfl | ⟨rfl, hd⟩)
      · exact ⟨by simpa only [identity] using D.one_mem, Or.inl rfl⟩
      · exact ⟨hd, Or.inr rfl⟩
  have ne : (0 : Labels) ≠ j.succ := Fin.succ_ne_zero j |>.symm
  by_cases h : e j.succ ∈ D
  · rw [intersectionSize, if_pos ((row_true e D j.succ).mpr h), groupSize]
    have s : (Finset.univ.filter fun k => row e (D ⊓ H) k) = {0,j.succ} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem k,
        Finset.mem_insert, Finset.mem_singleton, h, and_true]
    rw [s]
    simp [ne]
  · rw [intersectionSize, if_neg (fun he => h ((row_true e D j.succ).mp he)), groupSize]
    have s : (Finset.univ.filter fun k => row e (D ⊓ H) k) = {0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem k,
        Finset.mem_singleton, h, and_false, or_false]
    rw [s]
    simp

end LabelledSubgroups

section Tower

open Ideal

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsDomain B] [Module.Finite A B] [Module.Flat A B]
  [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]

/-- In a quadratic intermediate layer, the base residue degree and number
of primes are determined by intersection with the subgroup fixing the layer. -/
theorem middle_invariants {M J : Type*} [CommRing M] [IsDomain M]
    [Algebra A M] [Algebra M B] [IsScalarTower A M B]
    [Module.Finite A M] [Module.Finite M B] [Module.Flat A M] [Module.Flat M B]
    [Group J] [Finite J] [MulSemiringAction J M] [IsGaloisGroup J A M]
    (H : Subgroup G) [IsGaloisGroup H M B]
    (p : Ideal A) (q : Ideal M) (P : Ideal B)
    [p.IsPrime] [q.IsPrime] [P.IsPrime] [q.LiesOver p] [P.LiesOver q] [P.LiesOver p]
    [Algebra.HasSeparableResidueFieldsAt A B p]
    [Algebra.HasSeparableResidueFieldsAt A M p]
    [Algebra.HasSeparableResidueFieldsAt M B q]
    (hJ : Nat.card J = 2) :
    q.inertiaDeg A = P.inertiaDeg A / P.inertiaDeg M ∧
    (p.primesOver M).ncard =
      2 / (Nat.card (MulAction.stabilizer G P) / Nat.card (MulAction.stabilizer H P)) := by
  have f : q.inertiaDeg A * P.inertiaDeg M = P.inertiaDeg A :=
    (Ideal.inertiaDeg_tower (R := A) q P).symm
  have r : q.ramificationIdx A * P.ramificationIdx M = P.ramificationIdx A :=
    (Ideal.ramificationIdx_tower (R := A) q P).symm
  have fpos := Ideal.inertiaDeg_pos P M
  have dA := Ideal.card_stabilizer_eq (G := G) p P
  have dH := Ideal.card_stabilizer_eq (G := H) q P
  have dJ := Ideal.card_stabilizer_eq (G := J) p q
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G,
    Ideal.inertiaDegIn_eq_inertiaDeg p P G] at dA
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q P H,
    Ideal.inertiaDegIn_eq_inertiaDeg q P H] at dH
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p q J,
    Ideal.inertiaDegIn_eq_inertiaDeg p q J] at dJ
  have d : Nat.card (MulAction.stabilizer G P) =
      Nat.card (MulAction.stabilizer J q) * Nat.card (MulAction.stabilizer H P) := by
    calc
      _ = P.ramificationIdx A * P.inertiaDeg A := dA
      _ = (q.ramificationIdx A * q.inertiaDeg A) *
          (P.ramificationIdx M * P.inertiaDeg M) := by rw [← f, ← r]; ac_rfl
      _ = _ := congrArg₂ (· * ·) dJ.symm dH.symm
  have g := (group_degrees (G := J) p q).2
  rw [hJ] at g
  have pH : 0 < Nat.card (MulAction.stabilizer H P) := Nat.card_pos
  have pJ : 0 < Nat.card (MulAction.stabilizer J q) := Nat.card_pos
  constructor
  · rw [← f, Nat.mul_div_cancel _ fpos]
  · rw [d, Nat.mul_div_cancel _ pH, ← g, Nat.mul_div_cancel _ pJ]

theorem upper_inertia (p : Ideal A) (P : Ideal B) [p.IsPrime] [P.IsPrime] [P.LiesOver p]
    [Algebra.HasSeparableResidueFieldsAt A B p] :
    P.inertiaDeg A = Nat.card (MulAction.stabilizer G P) / Nat.card (P.inertia G) := by
  rw [(group_degrees (G := G) p P).1, Nat.mul_div_cancel_left _ Nat.card_pos]

/-- This holds for the integral closure tower, with the inherited action of
each labelled order-two subgroup on the common top field. -/
theorem tower_denominators {C : Type*} [CommRing C] (T : C)
    (M J : Fin 3 → Type*)
    [∀ j, CommRing (M j)] [∀ j, IsDomain (M j)]
    [∀ j, Algebra A (M j)] [∀ j, Algebra (M j) B] [∀ j, IsScalarTower A (M j) B]
    [∀ j, Module.Finite A (M j)] [∀ j, Module.Finite (M j) B]
    [∀ j, Module.Flat A (M j)] [∀ j, Module.Flat (M j) B]
    [∀ j, Group (J j)] [∀ j, Finite (J j)] [∀ j, MulSemiringAction (J j) (M j)]
    [∀ j, IsGaloisGroup (J j) A (M j)]
    (H : Fin 3 → Subgroup G) [∀ j, IsGaloisGroup (H j) (M j) B]
    (labels : Labels ≃ G) (identity : labels 0 = 1)
    (lines : ∀ j g, g ∈ H j ↔ g = 1 ∨ g = labels j.succ)
    (exponent : ∀ g : G, g^2=1) (cardJ : ∀ j, Nat.card (J j) = 2)
    (p : Ideal A) (P : Ideal B) (q : ∀ j, Ideal (M j))
    [p.IsMaximal] [P.IsMaximal] [P.LiesOver p]
    [∀ j, (q j).IsPrime] [∀ j, (q j).LiesOver p] [∀ j, P.LiesOver (q j)]
    [Finite (A ⧸ p)] [Finite (B ⧸ P)]
    [Finite (p.primesOver B)] [∀ j, Finite (p.primesOver (M j))]
    [Algebra.HasSeparableResidueFieldsAt A B p]
    [∀ j, Algebra.HasSeparableResidueFieldsAt A (M j) p]
    [∀ j, Algebra.HasSeparableResidueFieldsAt (M j) B (q j)] :
    localDenominator p B T * (1-T)^2 = ∏ j, localDenominator p (M j) T := by
  let D := MulAction.stabilizer G P
  let I := P.inertia G
  let d := row labels D
  let i := row labels I
  have counts := group_degrees (G := G) p P
  have bound : Nat.card D ≤ 2 * Nat.card I := by
    change Nat.card (MulAction.stabilizer G P) ≤ _
    rw [counts.1, mul_comm]
    exact Nat.mul_le_mul_right _ (residue_degree_le_two p P exponent)
  have ad := row_admissible labels identity D I (Ideal.inertia_le_stabilizer P) bound
  have td : topDegree d i = P.inertiaDeg A := by
    simpa only [d,i,topDegree,row_card,D,I] using (upper_inertia (G := G) p P).symm
  have tc : topCount d = (p.primesOver B).ncard := by
    have dc : 0 < Nat.card D := Nat.card_pos
    unfold topCount d
    rw [row_card, ← four_card labels, ← counts.2, Nat.mul_div_cancel _ dc]
  have mid (j : Fin 3) :
      middleDegree d i j = (q j).inertiaDeg A ∧
      middleCount d j = (p.primesOver (M j)).ncard := by
    have h := middle_invariants (J := J j) (H j) p (q j) P (cardJ j)
    have upper : P.inertiaDeg (M j) = intersectionSize d j / intersectionSize i j := by
      simp only [d,i]
      rw [intersection_card labels identity D (H j) j (lines j),
        intersection_card labels identity I (H j) j (lines j)]
      change _ = Nat.card (D.subgroupOf (H j)) / Nat.card (I.subgroupOf (H j))
      simp only [D,I,MulAction.stabilizer_subgroupOf,AddSubgroup.subgroupOf_inertia]
      exact upper_inertia (G := H j) (q j) P
    refine ⟨?_, ?_⟩
    · rw [middleDegree,td,← upper,← h.1]
    · simp only [middleCount,d,row_card,intersection_card labels identity D (H j) j (lines j),
        D,MulAction.stabilizer_subgroupOf,h.2]
  rw [localDenominator_eq (G:=G) p P, ← td, ← tc, denominator_identity T d i ad]
  apply Finset.prod_congr rfl
  intro j _
  rw [(mid j).1,(mid j).2,localDenominator_eq (G:=J j) p (q j)]

end Tower

section AbsoluteNorm

open Ideal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsDedekindDomain A] [IsDedekindDomain B] [Infinite A] [Infinite B] [Module.Finite A B]

/-- Rewrite the actual Dedekind denominator at the top primes in terms
of the norm of the common base prime and the relative residue degrees. -/
theorem absNorm_localDenominator (p : Ideal A) [Finite (p.primesOver B)] (s : ℂ) :
    localDenominator p B ((p.absNorm : ℂ)^(-s)) =
      (letI : Fintype (p.primesOver B) := Fintype.ofFinite _
       ∏ P : p.primesOver B, (1-(P.val.absNorm : ℂ)^(-s))) := by
  letI : Fintype (p.primesOver B) := Fintype.ofFinite _
  unfold localDenominator
  apply Finset.prod_congr rfl
  intro P _
  letI : P.val.IsPrime := P.property.1
  letI : P.val.LiesOver p := P.property.2
  rw [← Ideal.absNorm_pow_inertiaDeg p P.val, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

end AbsoluteNorm

section DedekindZeta

open scoped NumberField
open IsDedekindDomain Ideal

theorem hasProd_regrouped (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : HeightOneSpectrum (𝓞 K) =>
      (localDenominator p.asIdeal (𝓞 L) ((p.asIdeal.absNorm : ℂ)^(-s)))⁻¹)
      (NumberField.dedekindZeta L s) := by
  classical
  refine (DedekindZetaZeroFree.AbelianQuotient.primeEulerRegroup K L s hs).congr_fun fun p => ?_
  rw [absNorm_localDenominator, ← Finset.prod_inv_distrib, ← Finset.prod_coe_sort
    (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L))
    (fun Q => (1-(Q.absNorm : ℂ)^(-s))⁻¹)]
  let e : p.asIdeal.primesOver (𝓞 L) ≃ ↥(IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 L)) :=
    Equiv.subtypeEquivRight (fun _ => (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 L)).symm)
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

theorem zeta_identity_of_local (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (M : Fin 3 → Type) [∀ j, Field (M j)] [∀ j, NumberField (M j)]
    [∀ j, Algebra K (M j)] (s : ℂ) (hs : 1 < s.re)
    (localFactors : ∀ p : HeightOneSpectrum (𝓞 K),
      localDenominator p.asIdeal (𝓞 L) ((p.asIdeal.absNorm : ℂ)^(-s)) *
        (1-(p.asIdeal.absNorm : ℂ)^(-s))^2 =
      ∏ j, localDenominator p.asIdeal (𝓞 (M j)) ((p.asIdeal.absNorm : ℂ)^(-s))) :
    NumberField.dedekindZeta L s * (NumberField.dedekindZeta K s)^2 =
      ∏ j, NumberField.dedekindZeta (M j) s := by
  have hc := hasProd_regrouped K L s hs
  have hb := DedekindZetaZeroFree.AbelianQuotient.dedekindZeta_idealEulerProduct_hasProd K s hs
  have htop := hc.mul (hb.mul hb)
  have hmid := hasProd_prod fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
    hasProd_regrouped K (M j) s hs
  rw [pow_two]
  apply HasProd.unique htop
  convert hmid using 1
  funext p
  simpa only [mul_inv_rev,inv_pow,pow_two,Finset.prod_inv_distrib,mul_comm,mul_left_comm,mul_assoc,
    Pi.mul_apply] using congrArg Inv.inv (localFactors p)

/-- The actual Dedekind-zeta identity for the three quadratic layers of a
biquadratic number-field tower, on the half-plane of absolute convergence. -/
theorem dedekind_identity (K L G : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [Group G] [Finite G] [MulSemiringAction G (𝓞 L)]
    [IsGaloisGroup G (𝓞 K) (𝓞 L)]
    (M J : Fin 3 → Type) [∀ j, Field (M j)] [∀ j, NumberField (M j)]
    [∀ j, Algebra K (M j)] [∀ j, Algebra (M j) L] [∀ j, IsScalarTower K (M j) L]
    [∀ j, Group (J j)] [∀ j, Finite (J j)] [∀ j, MulSemiringAction (J j) (𝓞 (M j))]
    [∀ j, IsGaloisGroup (J j) (𝓞 K) (𝓞 (M j))]
    (H : Fin 3 → Subgroup G) [∀ j, IsGaloisGroup (H j) (𝓞 (M j)) (𝓞 L)]
    (labels : Labels ≃ G) (identity : labels 0 = 1)
    (lines : ∀ j g, g ∈ H j ↔ g = 1 ∨ g = labels j.succ)
    (exponent : ∀ g : G, g^2=1) (cardJ : ∀ j, Nat.card (J j) = 2)
    (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta L s * (NumberField.dedekindZeta K s)^2 =
      ∏ j, NumberField.dedekindZeta (M j) s := by
  apply zeta_identity_of_local K L M s hs
  intro p
  let P₀ := p.asIdeal
  let : P₀.IsMaximal := p.isPrime.isMaximal p.ne_bot
  obtain ⟨P, hp₁, hp₂⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P₀
  let : P.IsMaximal := hp₁
  let : P.LiesOver P₀ := hp₂
  let q (j : Fin 3) := P.under (𝓞 (M j))
  have nP := Ideal.ne_bot_of_mem_primesOver p.ne_bot (show P ∈ P₀.primesOver (𝓞 L) from ⟨hp₁.isPrime,hp₂⟩)
  let : Finite ((𝓞 K) ⧸ P₀) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  let : Finite ((𝓞 L) ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient nP
  letI qm (j : Fin 3) : (q j).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  letI qfinite (j : Fin 3) : Finite ((𝓞 (M j)) ⧸ q j) := by
    apply Ring.HasFiniteQuotients.finiteQuotient
    exact Ideal.ne_bot_of_mem_primesOver p.ne_bot (show q j ∈ P₀.primesOver (𝓞 (M j)) from
      ⟨inferInstance, inferInstance⟩)
  exact tower_denominators ((P₀.absNorm : ℂ)^(-s)) (fun j => 𝓞 (M j)) J H labels identity
    lines exponent cardJ P₀ P q

end DedekindZeta

end GenusBiquadraticEuler

#print axioms GenusBiquadraticEuler.denominator_identity
#print axioms GenusBiquadraticEuler.residue_degree_le_two
#print axioms GenusBiquadraticEuler.tower_denominators
#print axioms GenusBiquadraticEuler.absNorm_localDenominator
#print axioms GenusBiquadraticEuler.zeta_identity_of_local
#print axioms GenusBiquadraticEuler.dedekind_identity
