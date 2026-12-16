module

public import BitPublicPrepRate

@[expose] public section

/-! Compose bit bounds without counting the same page allowance twice.
The size component records the largest simultaneous row list and the
coefficient component adds the independent costs against that size. -/
namespace BitPrepRate

set_option autoImplicit false

structure Profile where
  pages : ℕ
  coeff : ℕ

def Fits (p : Profile) (work : ℕ) : Prop :=
  ∀ m : ℕ, p.pages ≤ m → work ≤ p.coeff * (m+1)^2

def empty : Profile := ⟨0,0⟩
def combine (p q : Profile) : Profile := ⟨max p.pages q.pages,p.coeff+q.coeff⟩
def twice (p : Profile) : Profile := ⟨p.pages,2*p.coeff⟩
def optional {α : Type} (o : Option α) (f : α → Profile) : Profile := (o.map f).getD empty

theorem nil : Fits empty 0 := fun _ _ => Nat.zero_le _

theorem add {p q : Profile} {x y : ℕ} (left : Fits p x) (right : Fits q y) :
    Fits (combine p q) (x+y) := by
  intro m h
  obtain ⟨a,b⟩ := max_le_iff.mp h
  exact (Nat.add_le_add (left m a) (right m b)).trans_eq
    (Nat.add_mul p.coeff q.coeff ((m+1)^2)).symm

theorem double {p : Profile} {x : ℕ} (h : Fits p x) : Fits (twice p) (2*x) := by
  intro m le
  exact (Nat.mul_le_mul_left 2 (h m le)).trans_eq (Nat.mul_assoc 2 p.coeff _).symm

theorem map {α : Type} (o : Option α) (f : α → Profile) (g : α → ℕ) (h : ∀ v, Fits (f v) (g v)) :
    Fits (optional o f) ((o.map g).getD 0) := by
  cases o with
  | none => exact nil
  | some v => exact h v

theorem reserve {p : Profile} {work : ℕ} (h : Fits p work) (k N m : ℕ)
    (count : p.pages ≤ m) (cost : p.coeff ≤ BitPublicPrepRate.weight k N) :
    work ≤ BitPublicPrepRate.prep k N m :=
  (h m count).trans (Nat.mul_le_mul cost ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

end BitPrepRate
