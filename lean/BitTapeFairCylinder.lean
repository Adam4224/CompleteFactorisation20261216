module

public import BitTapeFair

@[expose] public section

/-! The event of seeing a fixed word, followed by any measurable
suffix event, has the expected product probability. -/
noncomputable section
namespace BitTape.Fair
open MeasureTheory
open BitZFair (coin law coin_mass)
open Draw (Covers)

def cylinder (p : ℕ) (xs : List Bool) : Set Stream := {w | Covers w p xs}

theorem measurable_cylinder (p : ℕ) (xs : List Bool) : MeasurableSet (cylinder p xs) := by
  induction xs generalizing p with
  | nil => exact MeasurableSet.univ
  | cons b xs ih =>
    exact ((measurable_pi_apply p) (measurableSet_singleton b)).inter (ih (p+1))

def withTail (p : ℕ) (xs : List Bool) (S : Set Stream) :=
  cylinder p xs ∩ drop (p+xs.length) ⁻¹' S

theorem measurable_withTail (p : ℕ) (xs : List Bool) {S : Set Stream} (hs : MeasurableSet S) :
    MeasurableSet (withTail p xs S) :=
  (measurable_cylinder p xs).inter (measurable_drop _ hs)

theorem covers_drop (p q : ℕ) (w : Stream) (xs : List Bool) :
    Covers (drop p w) q xs ↔ Covers w (p+q) xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons b xs ih => rw [Covers,Covers,ih,Nat.add_assoc];rfl

theorem withTail_drop (p : ℕ) (xs : List Bool) (S : Set Stream) :
    withTail p xs S = drop p ⁻¹' withTail 0 xs S := by
  ext w
  change (Covers w p xs ∧ drop (p+xs.length) w ∈ S) ↔
    (Covers (drop p w) 0 xs ∧ drop (0+xs.length) (drop p w) ∈ S)
  rw [covers_drop,Nat.add_zero,Nat.zero_add]
  rw [show drop xs.length (drop p w) = drop (p+xs.length) w by
    funext i; simp only [drop,Nat.add_assoc]]

theorem pre_cons (b : Bool) (xs : List Bool) (S : Set Stream) :
    cons ⁻¹' withTail 0 (b::xs) S = {b} ×ˢ withTail 0 xs S := by
  ext z
  have e : drop 1 (cons z) = z.2 := by
    funext i
    rw [drop,Nat.add_comm 1]
    rfl
  change (Covers (cons z) 0 (b::xs) ∧ drop (0+(b::xs).length) (cons z) ∈ S) ↔
    z.1=b ∧ z.2 ∈ withTail 0 xs S
  rw [List.length_cons,Nat.zero_add,Covers,show xs.length+1=1+xs.length by omega,and_assoc]
  change z.1=b ∧ cons z ∈ withTail 1 xs S ↔ _
  rw [withTail_drop 1,Set.mem_preimage,e]

theorem withTail_zero (xs : List Bool) {S : Set Stream} (hs : MeasurableSet S) :
    law.real (withTail 0 xs S) = (1/2)^xs.length * law.real S := by
  induction xs with
  | nil =>
    have e : withTail 0 [] S = S := by
      ext w
      change (True ∧ drop 0 w ∈ S) ↔ _
      rw [true_and,show drop 0 w=w by funext i; simp [drop]]
    rw [e,List.length_nil,pow_zero,one_mul]
  | cons b xs ih =>
    have a := congrArg (fun μ : Measure Stream => μ (withTail 0 (b::xs) S)) cons_law
    rw [Measure.map_apply measurable_cons (measurable_withTail _ _ hs),pre_cons] at a
    rw [measureReal_def,←a,←measureReal_def,measureReal_prod_prod,coin_mass,ih,
      List.length_cons,pow_succ',mul_assoc]

theorem withTail_mass (p : ℕ) (xs : List Bool) {S : Set Stream} (hs : MeasurableSet S) :
    law.real (withTail p xs S) = (1/2)^xs.length * law.real S := by
  have a := congrArg (fun μ : Measure Stream => μ (withTail 0 xs S)) (drop_law p)
  rw [Measure.map_apply (measurable_drop p) (measurable_withTail _ _ hs),←withTail_drop] at a
  rw [measureReal_def,a,←measureReal_def,withTail_zero _ hs]

theorem cylinder_mass (p : ℕ) (xs : List Bool) :
    law.real (cylinder p xs) = (1/2)^xs.length := by
  simpa only [withTail,Set.preimage_univ,Set.inter_univ,probReal_univ,mul_one]
    using withTail_mass p xs MeasurableSet.univ

end BitTape.Fair
#print axioms BitTape.Fair.withTail_mass
#print axioms BitTape.Fair.cylinder_mass
