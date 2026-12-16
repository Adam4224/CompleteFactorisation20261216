module

public import BitXUncutFactorBlocks
public import BitXUncutRootBlocks
import all KalaiOuterAcceptance

@[expose] public section

/-! Uniform safety margin for the complete native class draw. It is linear
in the input size, independently of every chain, root and retry cap. -/
namespace BitXUncut

def margin (N : ℕ) : ℕ := 4*(N.size+2)+2

theorem margin_pos (N : ℕ) : 0<margin N := by unfold margin; omega

namespace Blocks
open FairCursorLaw (Cursor chain pureValue)
open KalaiBinaryClassCursor (Limits index label rectangles accepted factored rectangle propose)
open KalaiFactoredBits (readIndex readIndex_asCoin asCoin)
open KalaiLocalRootCRT KalaiPhysicalFilter KalaiClassLaw
open LiteralCRTAtoms (output)
open KalaiDyadicProposal (labels bandUpper)
open private labels_card_upper from KalaiOuterAcceptance

set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {B : ℕ}

theorem thin {α : Type*} (s m b : ℕ) (width : Nat.clog 2 m≤B)
    {p : Cursor (Option α)} (next : Safe B p) : Safe B (FairRootThinning.physical s m b p) := by
  let cont : Option ℕ→Cursor (Option α) := fun v=>match v with
    | none=>pureValue none | some i=>if i<s then p else pureValue none
  have same : FairRootThinning.physical s m b p = chain (index m b) cont := by
    funext w
    rw [FairRootThinning.physical,←readIndex_asCoin]
    cases h : readIndex m b w with
    | mk opt tail used=>
      cases opt with
      | none=>simp [index,cont,chain,pureValue,asCoin,h]
      | some i=>by_cases valid : i<s <;> simp [index,cont,chain,pureValue,asCoin,h,valid]
  rw [same]
  apply seq (index_safe m b width)
  intro w
  cases (index m b w).1 with
  | none=>exact pure _ _
  | some i=>
    dsimp only [cont]
    split
    · exact next
    · exact pure _ _

theorem root (N K b t : ℕ) (fs : List PrimePower) (cop : CoprimeChain (moduli fs))
    (capK : cap N≤2^K) (small : 4*K+2≤B) :
    Safe B (KalaiLocalRootCRT.run N fs cop b t) := by
  let ms:=moduli fs
  let D:=disc N
  by_cases hi : modulus ms≤cap N
  · have size:=hi.trans capK
    have room : modulus ms≤2^B := size.trans (Nat.pow_le_pow_right (by decide) (by omega))
    let f : Tables D ms→Cursor (Option (Reduced N)) := fun c=>
      FairRootThinning.physical (sizeProduct D ms c) (4*carriedWeight fs) b
        (fun w=>((chooseAll b ms c w).1.bind (output N ms cop),(chooseAll b ms c w).2))
    have more (c : Tables D ms) : Safe B (f c) := by
      have ix := indices D b ms c room (moduli_positive fs)
      have width : Nat.clog 2 (4*carriedWeight fs)≤B := by
        rw [carried_weight fs cop]
        exact (KalaiSamplerCost.coin_bits (modulus_positive fs) size).trans small
      exact thin _ _ _ width (map ix (fun z=>z.bind (output N ms cop)))
    have eq : KalaiLocalRootCRT.run N fs cop b t =
          chain (prepareAll D b t fs) (fun z=>z.elim (pureValue none) f) := by
      funext w
      cases h : prepareAll D b t fs w with
      | mk z rest=>
        cases z with
        | none=>simp only [KalaiLocalRootCRT.run,ite_eq_left (show modulus (moduli fs)≤cap N from hi),
            show prepareAll (disc N) b t fs w=(none,rest) from h,chain,h,Option.elim,pureValue]
        | some c=>
          simp only [KalaiLocalRootCRT.run,hi,ite_eq_left,show prepareAll (disc N) b t fs w=(some c,rest) from h,
            chain,Option.elim,f,FairRootThinning.physical,D,ms,output]
          rfl
    rw [eq]
    apply seq (tables D b t fs room)
    intro w
    cases (prepareAll D b t fs w).1 with
    | none=>exact pure _ _
    | some c=>exact more c
  · have eq : KalaiLocalRootCRT.run N fs cop b t=pureValue none := by
      funext w
      unfold KalaiLocalRootCRT.run
      rw [ite_eq_right (show ¬modulus (moduli fs)≤cap N from hi)]
      rfl
    rw [eq]
    exact pure _ _

theorem rectangle_safe (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N K i j : ℕ) (L : Limits) (ok : 2*i+j≤K) (capK : cap N≤2^K) (small : 4*K+2≤B) :
    Safe B (rectangle rh grh N K i j L) := by
  have band (s : ℕ) (hs : s≤K) : Nat.clog 2 (bandUpper s)≤B := by
    have bound : bandUpper s≤2^(s+1) := Nat.sub_le _ _
    exact ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr bound).trans (by omega)
  have middle : Nat.clog 2 (2^(K-2*i-j))≤B := by
    rw [Nat.clog_pow _ _ (by decide : 1<2)]
    omega
  have offset : Nat.clog 2 (2^(i+1))≤B := by
    rw [Nat.clog_pow _ _ (by decide : 1<2)]
    omega
  unfold rectangle
  apply optional (retry (factored_safe rh grh _ _ _ _ (band i (by omega))) L.inner)
  intro _ d _
  apply optional (retry (factored_safe rh grh _ _ _ _ (band j (by omega))) L.inner)
  intro _ u _
  apply optional (retry (factored_safe rh grh _ _ _ _ middle) L.inner)
  intro _ v _
  apply optional (index_safe _ _ offset)
  intro _ b _
  split
  · exact root N K L.blocks L.trials _ _ capK small
  · exact pure _ none

theorem label_safe (K b : ℕ) (small : 4*K+2≤B) : Safe B (label K b) := by
  have width : Nat.clog 2 (rectangles K).length≤B := by
    rw [LiteralRectangleLabel.length_eq]
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    calc
      _ ≤ (K+1)^2 := labels_card_upper K
      _ ≤ (2^(K+1))^2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=K+1)).le _
      _ ≤ 2^B := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold label
  apply optional (index_safe _ b width)
  intro _ i _
  exact pure _ _

theorem class_safe (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (L : Limits) :
    Safe (margin N) (accepted rh grh N L) := by
  let K := Nat.clog 2 (cap N)
  have bound : K ≤ N.size+2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    rw [pow_add,mul_comm (2^N.size)]
    exact (Nat.sqrt_le_self _).trans (Nat.mul_le_mul_left 4 (Nat.lt_size_self N).le)
  have small : 4*K+2 ≤ margin N := by unfold margin; omega
  unfold accepted propose
  apply retry
  apply optional (label_safe K L.blocks small)
  intro w x seen
  exact rectangle_safe rh grh N K _ _ L (BoundedRectangleWord.legal_of_label seen)
    (KalaiOuterAcceptance.scale_covers N) small

end Blocks
end BitXUncut

set_option linter.hashCommand false in
#print axioms BitXUncut.Blocks.class_safe
