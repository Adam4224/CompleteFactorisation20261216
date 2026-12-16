module

public import BitYReconstructBuildProducts

@[expose] public section

noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost
open BitYPublic (RAtom RWord RRecords)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open LiteralPhysicalFieldData (atomWord copies)
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run width mulTicks scaleRun productRun)
open BitPublicBackendClock (atomsRun productsOn)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {x y z ρ u t r : T} {A B i j k l n : ℕ}


def combineProducts (A n : ℕ) (a : ℤ) (low : Word) (xs : List Atom) :=
  paired A low (atomsRun A a xs) (initial low.length 1) (secondList a low.length xs)
    (productsFee A low.length xs.length n a)

def multiplyProducts : T := .app (.lam productsLast) buildProducts

def combineProductsWork (B : ℕ) := atomsWork B + multiplyWork B + 7*(30*B+50) +
  (10*feeBook B+240*B+600)

theorem combineProducts_le (A d m n first p q B : ℕ) (a : ℤ) :
    1+(atomsWork B*first+buildCost B d m a)+
      (multiplyWork B*p+multiplyWork B*q+240*B+250)+1 ≤
    combineProductsWork B*(first+p+q+productsFee A d m n a) := by
  let total := first+p+q+productsFee A d m n a
  have big : A+d+m+n+width a+1≤total := (fee_ge A d m n a).trans (Nat.le_add_left _ _)
  have f := Nat.mul_le_mul_left (atomsWork B) (show first≤total by unfold total; omega)
  have g := Nat.mul_le_mul_left (multiplyWork B) (show p+q≤total by unfold total; omega)
  rw [Nat.mul_add] at g
  have h := Nat.le_mul_of_pos_right (10*feeBook B+240*B+600) (show 0<total by omega)
  have s := Nat.mul_le_mul (show d+1≤total by omega) (le_refl (30*B+50))
  have t := Nat.mul_le_mul (show m≤total by omega) (show 15*B+18≤30*B+50 by omega)
  have v := Nat.mul_le_mul (show m≤total by omega) (show 15*B+22≤30*B+50 by omega)
  have w := Nat.mul_le_mul (show width a≤total by omega) (show 68≤30*B+100 by omega)
  rw [Nat.mul_comm (width a) _, Nat.mul_comm total _,show 30*B+100=30*B+50+50 by omega,
    Nat.add_mul (30*B+50)] at w
  have u := Nat.mul_le_mul_right total (show 50≤30*B+50 by omega)
  rw [Nat.mul_comm total] at s t v
  dsimp only [total] at f g h s t v w u
  unfold combineProductsWork buildCost
  rw [Nat.add_mul _ (10*feeBook B+240*B+600), Nat.add_mul (atomsWork B+multiplyWork B), Nat.add_mul (atomsWork B), Nat.mul_assoc 7]
  omega

theorem combineProducts_counted (A n : ℕ) (a : ℤ) (low : Word) (xs : List Atom) (ρ : T)
    (fit : (combineProducts A n a low xs).2.size≤B) :
    Within multiplyProducts (push (productData A a low n xs) multiplyProducts ρ)
      (runTree pairWords (combineProducts A n a low xs)) (combineProductsWork B*(combineProducts A n a low xs).2) := by
  let first := atomsRun A a xs
  let one := initial low.length 1
  let second := secondList a low.length xs
  let fee := productsFee A low.length xs.length n a
  let p := productRun A low first.1 one
  let q := productRun A low second one
  change (first.2+p.2+q.2+fee).size≤B at fit
  have f := (Nat.size_le_size (show first.2≤first.2+p.2+q.2+fee by omega)).trans fit
  have w := (Nat.size_le_size (show fee≤first.2+p.2+q.2+fee by omega)).trans fit
  have h := build_products A n a low xs (.pair multiplyProducts ρ) f w
  have t := pair_counted A n a low xs first one second fee multiplyProducts ρ fit
  exact (Within.app .lam h t).mono (combineProducts_le A low.length xs.length n first.2 p.2 q.2 B a)

end BitYReconstruct
#print axioms BitYReconstruct.combineProducts_counted
