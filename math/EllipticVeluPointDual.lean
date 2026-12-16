module

public import EllipticVeluFamily

@[expose] public section

/-! Astra 6.2. Construct both pointwise dual identities for an actual
decoded Vélu quotient. Multiplication by the finite kernel cardinality
descends uniquely to its surjective geometric-point map. -/
noncomputable section
namespace EllipticVeluPointDual
open EllipticOrdinaryLocalMass (Curves Forms)
open EllipticQuotientTorsion (Points baseFrobenius)
open EllipticPrimitiveOrdinaryMass (QuotientDual)
open EllipticVeluFamily EllipticGeneratedKernel
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 7200000
set_option maxRecDepth 12000

section Descent
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable (f : A→+B) (onto : Function.Surjective f) (d : ℕ)
variable (kills : ∀ x∈f.ker,d • x=0)

include kills in
theorem scale_agrees {x y : A} (h : f x=f y) : d • x=d • y := by
  apply sub_eq_zero.mp
  rw [←nsmul_sub]
  apply kills
  change f (x-y)=0
  rw [map_sub,h,sub_self]

def descend : B→+A where
  toFun y := d • (onto y).choose
  map_zero' := by
    calc
      d • (onto 0).choose = d • (0:A) :=
        scale_agrees f d kills ((onto 0).choose_spec.trans (map_zero f).symm)
      _ = 0 := nsmul_zero d
  map_add' y z := by
    rw [←nsmul_add]
    apply scale_agrees f d kills
    rw [(onto (y+z)).choose_spec,map_add,(onto y).choose_spec,(onto z).choose_spec]

theorem descend_left (x : A) : descend f onto d kills (f x)=d • x :=
  scale_agrees f d kills (onto (f x)).choose_spec

theorem descend_right (y : B) : f (descend f onto d kills y)=d • y := by
  change f (d • (onto y).choose)=_
  rw [map_nsmul,(onto y).choose_spec]

theorem descend_unique (g : B→+A) (h : ∀ x,g (f x)=d • x) : g=descend f onto d kills := by
  ext y
  obtain ⟨x,rfl⟩ := onto y
  rw [h,descend_left]

theorem descend_commutes (s : A→+A) (t : B→+B)
    (h : ∀ x,f (s x)=t (f x)) (y : B) :
    descend f onto d kills (t y)=s (descend f onto d kills y) := by
  obtain ⟨x,rfl⟩ := onto y
  rw [←h,descend_left,descend_left,map_nsmul]

end Descent

variable {p m : ℕ} [Fact p.Prime] {c : Curves p m}

theorem quotient_onto (S : Source c) (q : Forms p m) : Function.Surjective (quotient S q) := by
  letI := S.finite q
  exact (EllipticShortPointScaling.fromRepresentative (selected S q) (fibre S q)).symm.surjective.comp
    (decoded S q).onto

theorem quotient_kernel (S : Source c) (q : Forms p m) :
    (quotient S q).ker=generated S.lifts (S.basis q) := by
  letI := S.finite q
  let e := EllipticShortPointScaling.fromRepresentative (selected S q) (fibre S q)
  ext P
  change e.symm ((decoded S q).map P)=0 ↔ P∈generated S.lifts (S.basis q)
  have hz : e.symm ((decoded S q).map P) = 0 ↔ (decoded S q).map P = 0 :=
    ⟨fun h => e.symm.injective (h.trans (map_zero e.symm).symm),
      fun h => (congrArg e.symm h).trans (map_zero e.symm)⟩
  have hk : (decoded S q).map P = 0 ↔ P ∈ generated S.lifts (S.basis q) := by
    change P ∈ (decoded S q).map.ker ↔ _
    exact Iff.of_eq (congrArg (fun H => P ∈ H) (decoded S q).kernel)
  exact hz.trans hk

def degree (S : Source c) (q : Forms p m) : ℕ := Nat.card (generated S.lifts (S.basis q))

theorem degree_kills (S : Source c) (q : Forms p m) :
    ∀ (x : Points c), x ∈ (quotient S q).ker → degree S q • x=0 := by
  letI := S.finite q
  intro x member
  rw [quotient_kernel] at member
  let y : generated S.lifts (S.basis q) := ⟨x,member⟩
  have annihilate : degree S q • y=0 := card_nsmul_eq_zero'
  exact congrArg Subtype.val annihilate

/-- The prescribed ordinary quotient has the required group dual at
its actual finite kernel cardinality. The geometric composite trace
identities remain independent input. -/
def actual (S : Source c) (q : Forms p m) : QuotientDual (EllipticVeluFamily.actual S) q where
  map := descend (quotient S q) (quotient_onto S q) (degree S q) (degree_kills S q)
  degree := degree S q
  unit := by
    letI := S.finite q
    exact unitCard S.lifts (S.basis q)
  duality := descend_right (quotient S q) (quotient_onto S q) (degree S q) (degree_kills S q)
  quotientCommutes := quotientFrobenius S q
  dualCommutes := descend_commutes (quotient S q) (quotient_onto S q) (degree S q) (degree_kills S q)
    (baseFrobenius c) (baseFrobenius (selected S q)) (quotientFrobenius S q)

end EllipticVeluPointDual
set_option linter.hashCommand false in
#print axioms EllipticVeluPointDual.descend_unique
set_option linter.hashCommand false in
#print axioms EllipticVeluPointDual.actual
