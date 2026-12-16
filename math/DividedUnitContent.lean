module

public import PhysicalSmoothSieve
public import PhysicalUnitCorrection
public import PhysicalSieveRates
public import PhysicalContentSource

@[expose] public section

/-! Astra 6.2. Divide an exact determinant content before imposing its
unit sieve. The natural endpoints and every repeated prime of the
determinant are retained. -/
noncomputable section
namespace DividedUnitContent
open Finset Real Filter ContentProjection CellPeriods ScalarPopulations
open scoped BigOperators Classical Topology

def cofactorModulus (h K t : ℕ) := h*(K/t)

def unitCell (x len h K t : ℕ) :=
  cell (x/t) (MarkedSaddle.width x len t) (cofactorModulus h K t)

theorem belongs (x len h K t j : ℕ) (kp : 0<K) (ht : t∣K) (hk : h.Coprime K) :
    t*j ∈ fibre x len h K t ↔ j∈unitCell x len h K t := by
  have tp := Nat.pos_of_dvd_of_pos ht kp
  have factor := Nat.mul_div_cancel' ht
  have th : t.Coprime h := (hk.coprime_dvd_right ht).symm
  have gcdEq : (t*j).gcd K=t ↔ j.Coprime (K/t) := by
    calc (t*j).gcd K=t ↔ t*(j.gcd (K/t))=t := by
           rw [←Nat.gcd_mul_left, factor]
         _ ↔ _ := by
           change _ ↔ j.gcd (K/t)=1
           constructor
           · intro eq
             apply Nat.eq_of_mul_eq_mul_left tp
             simpa only [mul_one] using eq
           · intro eq; rw [eq,mul_one]
  simp only [fibre, unitCell, cell, cofactorModulus,mem_filter, mem_Ioc,
    MarkedSaddle.endPoint, Nat.div_lt_iff_lt_mul tp, Nat.le_div_iff_mul_le tp,
    Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, th,true_and,gcdEq]
  rw [Nat.mul_comm j t]
  tauto

theorem fibreImage (x len h K t : ℕ) (kp : 0<K) (ht : t∣K) (hk : h.Coprime K) :
    fibre x len h K t = (unitCell x len h K t).image (t*·) := by
  ext n
  constructor
  · intro hn
    have eq := (mem_filter.mp hn).2
    obtain ⟨j,hj⟩ := eq ▸ Nat.gcd_dvd_left n K
    exact mem_image.mpr ⟨j,(belongs _ _ _ _ _ _ kp ht hk).mp (hj ▸ hn),hj.symm⟩
  · intro hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact (belongs _ _ _ _ _ _ kp ht hk).mpr hj

theorem meanAfterDivision (x len h K t : ℕ) (kp : 0<K) (ht : t∣K) (hk : h.Coprime K)
    (f : ℕ→ℝ) :
    mean (cell x len h) (fun n => n.gcd K) f t =
    PhasePooling.average (unitCell x len h K t) (fun j => f (t*j)) := by
  change (∑n∈fibre x len h K t,f n)/((fibre x len h K t).card:ℝ)=_
  rw [fibreImage _ _ _ _ _ kp ht hk]
  have inj : Function.Injective (fun j : ℕ => t*j) := fun _ _ e =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos ht kp) e
  rw [card_image_of_injective _ inj, sum_image (fun _ _ _ _ e => inj e)]
  rfl

theorem ordinaryAfterDivision (x len h K t y : ℕ) (kp : 0<K) (ht : t∣K) (hk : h.Coprime K) :
    mean (cell x len h) (fun n => n.gcd K) (ordinary y) t =
      if SmoothIntervals.smooth y t then PhasePooling.average (unitCell x len h K t) (ordinary y) else 0 := by
  rw [meanAfterDivision _ _ _ _ _ kp ht hk]
  have split (j : ℕ) : SmoothIntervals.smooth y (t*j) ↔
      SmoothIntervals.smooth y t ∧ SmoothIntervals.smooth y j := by
    constructor
    · intro h
      exact ⟨Nat.mem_smoothNumbers_of_dvd h (dvd_mul_right _ _),
             Nat.mem_smoothNumbers_of_dvd h (dvd_mul_left _ _)⟩
    · rintro ⟨t0,j0⟩; exact Nat.mul_mem_smoothNumbers t0 j0
  by_cases sm : SmoothIntervals.smooth y t
  · rw [if_pos sm]
    congr 1
    funext j
    simp [ordinary,split j,sm]
  · simp [PhasePooling.average,ordinary,split,sm]

end DividedUnitContent
#print axioms DividedUnitContent.ordinaryAfterDivision
