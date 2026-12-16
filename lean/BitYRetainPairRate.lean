module

public import BitYRetainPair

@[expose] public section

/-! The polynomial bound specializes to the original input bit size
on every pair of reduced classes. No screening or guard hypothesis. -/
namespace BitYGauss
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open BitYMetadata (Signed)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {S U : Type} {e : S → T} {w : S → ℕ}

open BitYBackend (Rate)
open BitYRetainGauss (width)
open KalaiClassLaw (Reduced disc)
open PrivateCanonicalProduct (PairCode)
noncomputable section
variable {N : ℕ} (I J : Reduced N)

def actual := Request.mk (disc N) (.ofAccepted I) (.ofAccepted J)

theorem fields : I.a.size ≤ N.size+3 ∧ I.r.natAbs.size ≤ N.size+3 := by
  have bound : I.a^2 ≤ 4*N := I.leading_square_bound
  have u := (Nat.size_le_size (show I.a≤4*N by nlinarith)).trans (BitYArithmetic.size_mul 4 N)
  rw [show Nat.size 4=3 from rfl] at u
  have a := I.lower
  have b := I.upper
  have r := Nat.size_le_size (show I.r.natAbs≤I.a by omega)
  omega

theorem actual_weight : weight (actual I J)+2 ≤ 25*N.size+88 := by
  have u := fields I
  have v := fields J
  have h : (disc N).natAbs.size ≤ N.size+2 := by
    rw [disc,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
    have b := BitYArithmetic.size_mul 3 N
    rw [show Nat.size 3=2 from rfl] at b
    change (3*N).size≤_
    omega
  have p : peak (shape (disc N) (.ofAccepted I) (.ofAccepted J)) ≤ 4 * width N :=
    peak_le I J
  unfold width at p
  change (disc N).natAbs.size + I.a.size + I.r.natAbs.size + J.a.size + J.r.natAbs.size +
    peak (shape (disc N) (.ofAccepted I) (.ofAccepted J)) + 2 ≤ _
  omega

def price (N : ℕ) := (25*N.size+88)^exponent + 50

theorem applied {D X Y ρ : T} {i j k : ℕ} (h : Within D ρ (integer (disc N)) i)
    (x : Within X ρ (repr (.ofAccepted I)) j) (y : Within Y ρ (repr (.ofAccepted J)) k) :
    Within (.app (.app (.app code D) X) Y) ρ (output (actual I J)) (i+j+k+price N) := by
  have a := counted (x:=repr (.ofAccepted I)) (y:=repr (.ofAccepted J)) (actual I J)
    ⟨rfl,rfl,trivial⟩ ⟨rfl,rfl,trivial⟩ h x y
  have b := Nat.pow_le_pow_left (actual_weight I J) exponent
  exact a.mono (by unfold price; omega)

theorem price_rate {X : ℕ → Type} : Rate (X:=X) 0 (fun N _ => price N) :=
  ((((Rate.c 25).left Rate.bits).add (Rate.c 88)).pow exponent).add (Rate.c 50)

end
end BitYGauss
#print axioms BitYGauss.applied
#print axioms BitYGauss.price_rate
