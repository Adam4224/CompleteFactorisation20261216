module

public import EuclideanFloorSum

@[expose] public section

/-! Astra 6.2. Integer Euclidean quotient extraction handles the
negative slopes of genuine printed strips. All live recursive
parameters are then natural numbers. -/
namespace SignedEuclideanFloorSum

open Finset
open scoped BigOperators

def spec (h m : ℕ) (a c : ℤ) : ℤ := ∑j ∈ range h,(a*(j:ℤ)+c)/(m:ℤ)

def eval (h m : ℕ) (a c : ℤ) : ℤ :=
  (a/(m:ℤ))*((h*(h-1)/2:ℕ):ℤ)+(c/(m:ℤ))*(h:ℤ)+
    (EuclideanFloorSum.eval h m (a%(m:ℤ)).toNat (c%(m:ℤ)).toNat:ℤ)

theorem correct {h m : ℕ} {a c : ℤ} (mp : 0<m) : eval h m a c=spec h m a c := by
  let an := (a%(m:ℤ)).toNat
  let cn := (c%(m:ℤ)).toNat
  have m0 : (m:ℤ)≠0 := (Int.ofNat_lt.mpr mp).ne'
  have aMod : (an:ℤ)=a%(m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ m0)
  have cMod : (cn:ℤ)=c%(m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ m0)
  have point (j : ℕ) : (a*(j:ℤ)+c)/(m:ℤ)=
      ((((an*j+cn)/m):ℕ):ℤ)+(a/(m:ℤ))*(j:ℤ)+c/(m:ℤ) := by
    have shape : a*(j:ℤ)+c=((an:ℤ)*(j:ℤ)+cn)+(m:ℤ)*((a/(m:ℤ))*(j:ℤ)+c/(m:ℤ)) := calc
      _ = ((a%(m:ℤ))+(m:ℤ)*(a/(m:ℤ)))*(j:ℤ)+((c%(m:ℤ))+(m:ℤ)*(c/(m:ℤ))) :=
        congrArg₂ (fun x y=>x*(j:ℤ)+y) (Int.emod_add_mul_ediv a m).symm (Int.emod_add_mul_ediv c m).symm
      _ = _ := by rw [aMod,cMod];ring
    rw [shape,Int.add_mul_ediv_left _ _ m0,add_assoc,Int.natCast_ediv,Nat.cast_add,Nat.cast_mul]
  change _+(EuclideanFloorSum.eval h m an cn:ℤ)=_
  rw [EuclideanFloorSum.correct,EuclideanFloorSum.spec,spec]
  simp only [point,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have weighted : (∑j∈range h,(a/(m:ℤ))*(j:ℤ))=(a/(m:ℤ))*(∑j∈range h,(j:ℤ)) :=
    (Finset.mul_sum ..).symm
  have triangle : (∑j∈range h,(j:ℤ))=((h*(h-1)/2:ℕ):ℤ) := by
    rw [←sum_range_id]
    simp
  rw [weighted,triangle]
  push_cast
  simp only [mul_comm (c/(m:ℤ)) (h:ℤ),add_comm,add_left_comm,add_assoc]

end SignedEuclideanFloorSum
