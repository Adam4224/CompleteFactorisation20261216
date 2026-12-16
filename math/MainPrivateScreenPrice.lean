module

public import MainPrivateScreenCharge
public import Mathlib.Data.Nat.Size

@[expose] public section

noncomputable section
namespace MainPrivateScreenPrice
open Filter Finset Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation MainRoutedSchedule
open PrivateWindowPopulations PrivateWindowMinimum KalaiClassLaw
open MainPrivateScreenCharge (k)
open MainFivePhysicalMass (numerator denominator)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def window (N : ℕ) (j : Fin 5) :=
  (2*k N j*radius N j+1)*((k N j).factorial*(16384*N.size.size^2)^(k N j))
def cost (N : ℕ) := 256*(normTargetBits N+6)^2*∏ j : Fin 5,window N j

private theorem each {w c k R b : ℕ} (hw : 64*R≤8192*b^2*(2*w+1)) :
    ((2*k*w+1)*(k.factorial*(64*R)^k))*(2^(k*c)*2^k) ≤
      ((2*w+1)^k*2^(k*c))*((2*k*w+1)*(k.factorial*(16384*b^2)^k)) := by
  have p := Nat.pow_le_pow_left hw k
  rw [mul_pow (8192*b^2) (2*w+1)] at p
  have u:=Nat.mul_le_mul_left ((2*k*w+1)*k.factorial*2^(k*c)*2^k) p
  have two : 16384*b^2 = 2*(8192*b^2) := by ring
  rw [two,mul_pow (2:ℕ) (8192*b^2)]
  calc
    _ = ((2*k*w+1)*k.factorial*2^(k*c)*2^k)*(64*R)^k := by ac_rfl
    _ ≤ _ := u
    _ = _ := by ring

theorem relative :
    ∀ᶠ N : ℕ in atTop, denominator N*Fintype.card (Reduced N) ≤ numerator N*cost N := by
  filter_upwards [MainPrivateScreenCharge.target,MainPrivateScreenCharge.widthCost,
    eventually_gt_atTop (0:ℕ)] with N tgt price pos
  let a (j : Fin 5) := (2*k N j*radius N j+1)*((k N j).factorial*(64*topBits N)^(k N j))
  let b (j : Fin 5) := 2^(k N j*centre N j)*2^(k N j)
  let c (j : Fin 5) := (2*radius N j+1)^(k N j)*2^(k N j*centre N j)
  have time : 2^normTargetBits N≤∏ j : Fin 5,b j := by
    dsimp only [b]
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) tgt
  have cls := (MainPrivateScreenCharge.classUpper pos).trans (Nat.mul_le_mul_left _ time)
  have joint : (∏ j : Fin 5,a j)*(∏ j : Fin 5,b j) ≤ (∏ j : Fin 5,c j)*∏ j : Fin 5,window N j := by
    rw [←prod_mul_distrib,←prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => each (c:=centre N j) (k:=k N j) (price j))
  let poly:=256*(normTargetBits N+6)^2
  calc
    _ ≤ (∏ j : Fin 5,a j)*(poly * ∏ j : Fin 5,b j) := Nat.mul_le_mul_left _ cls
    _ = poly*((∏ j : Fin 5,a j)*∏ j : Fin 5,b j) := by ac_rfl
    _ ≤ poly*((∏ j : Fin 5,c j)*∏ j : Fin 5,window N j) := Nat.mul_le_mul_left _ joint
    _ = _ := by change poly*((∏ j : Fin 5,c j)*∏ j : Fin 5,window N j) =
                       (∏ j : Fin 5,c j)*(poly*∏ j : Fin 5,window N j)
                ac_rfl

open FifthIncoming FifthIncomingPublic FifthIncomingNormalization MainTopRecursiveInterface
open FifthCleanOctaves (onField fieldMono)
theorem acquired (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n K : ℕ) (hK : cap N≤2^K),(deg : n+2=mainDegree N) → Odd N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (mo : F.Monic) (ir : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A:=asInternal deg mo ir fd base
      let u:=originalSampler N large sp
      onField u N n (fun Q r xs=>if MainFivePhysicalMass.firstHit hK (MainFivePrivateClasses.mask A base.form Q r xs) <
          1/(cost N:ℝ) then 1 else 0) ≤ (D N)^(-2*B N)+1/16 := by
  filter_upwards [relative,MainFivePhysicalMass.physical rh grh,MainRoutedSchedule.smallTime,
    eventually_gt_atTop (0:ℕ)] with N estimate bound big pos
  intro n K hK deg odd rough F mo ir fd base large sp A u
  let mask:=MainFivePrivateClasses.mask A base.form
  let price:=(numerator N:ℝ)/((denominator N:ℝ)*Fintype.card (Reduced N))
  have largeT : 0<topBits N := by have := big.1; omega
  have sumPos : 0<denominator N := Finset.prod_pos (fun j _ =>
    Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.mul_pos (by decide : 0<64) largeT))))
  have dpos : (0:ℝ)<(denominator N:ℝ)*Fintype.card (Reduced N) :=
    mul_pos (Nat.cast_pos.mpr sumPos) (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_reduced pos)))
  have sz : 0<N.size.size := Nat.size_pos.mpr (Nat.size_pos.mpr pos)
  have wh (j : Fin 5) : 0<window N j := Nat.mul_pos (Nat.succ_pos _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.mul_pos (by decide : 0<16384) (Nat.pow_pos sz))))
  have costPos : (0:ℝ)<cost N := Nat.cast_pos.mpr (Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun j _ => wh j)))
  have comparison : 1/(cost N:ℝ)≤price := by
    apply (div_le_div_iff₀ costPos dpos).mpr
    rw [one_mul]
    exact_mod_cast estimate
  apply le_trans (fieldMono u N n _ (fun Q r xs=>if MainFivePhysicalMass.firstHit hK (mask Q r xs)<price then 1 else 0) _)
    (bound n K hK deg odd rough F mo ir fd base large sp)
  intro Q _ r _ xs
  by_cases short : MainFivePhysicalMass.firstHit hK (mask Q r xs)<1/(cost N:ℝ)
  · rw [if_pos short,if_pos (short.trans_le comparison)]
  · rw [if_neg short]
    split <;> norm_num
end MainPrivateScreenPrice
#print axioms MainPrivateScreenPrice.relative
#print axioms MainPrivateScreenPrice.acquired
