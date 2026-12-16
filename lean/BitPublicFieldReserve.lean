module

public import BitPublicFieldPrice

@[expose] public section

/-! Astra 6.2. A public field may reserve before forming the long
products. Only a coefficient-width allowance enters the root budget. -/
namespace BitPublicFieldReserve

open LiteralPublicOrder (Word)
open BitArchiveProductCost (mass)
open BitPublicOrderClock (multiplyTicks hornerTicks)
open BitPublicLiftPrice (stepPrice mapPrice addPrice scalePrice subPrice linearPrice)
open BitPublicSeedPrice (shiftWidth checkPrice checkWidth)
open BitPublicBranchPrice (seedPrice branchWidth branchPrice comparisonPrice)
open BitPublicRootPrice
open BitPublicFieldPrice
open BitPublicModularClock (answerRun unitTicks)

set_option maxHeartbeats 10500000
set_option maxRecDepth 25000

private theorem multiply_mono (A d v L u w u' w' : ℕ) (hu : u≤u') (hw : w≤w') :
    multiplyTicks A d v u w L≤multiplyTicks A d v u' w' L := by
  unfold multiplyTicks hornerTicks
  gcongr

private theorem map_mono (A d u v u' v' : ℕ) (hu : u≤u') (hv : v≤v') :
    mapPrice A d u v≤mapPrice A d u' v' := by
  have sum := Nat.add_le_add_right (Nat.add_le_add hu hv) 1
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sum 2))) _

private theorem sub_mono (A d w w' : ℕ) (h : w≤w') : subPrice A d w≤subPrice A d w' := by
  unfold subPrice scalePrice addPrice linearPrice
  gcongr

private theorem add_mono (A d w w' : ℕ) (h : w≤w') : addPrice A d w≤addPrice A d w' := by
  unfold addPrice linearPrice
  gcongr

private theorem scale_mono (A d w w' : ℕ) (h : w≤w') : scalePrice A d w≤scalePrice A d w' := by
  unfold scalePrice linearPrice
  gcongr

private theorem check_mono (A : ℕ) (low : Word) (U U' : ℕ) (h : U≤U') :
    checkPrice A low U≤checkPrice A low U' := by
  let d := low.length
  let v := (mass low).size
  let L := (1+mass low).size
  have u : checkWidth low U≤checkWidth low U' := by unfold checkWidth; omega
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 4 (multiply_mono A d v L _ _ _ _ u u))
      (Nat.mul_le_mul_left 4 (sub_mono A d _ _ u)))
      (Nat.mul_le_mul_left 4 (map_mono A d _ 4 _ 4 (Nat.add_le_add_right u 1) le_rfl))) _

private theorem step_mono (A : ℕ) (low : Word) (W W' : ℕ) (h : W≤W') :
    stepPrice A low W≤stepPrice A low W' := by
  let d := low.length
  let v := (mass low).size
  let L := (1+mass low).size
  have l : BitPublicLiftPrice.intermediateWidth low W≤BitPublicLiftPrice.intermediateWidth low W' := by
    unfold BitPublicLiftPrice.intermediateWidth
    omega
  have m1 := Nat.mul_le_mul_left 5 (multiply_mono A d v L _ _ _ _ l l)
  have m2 := Nat.mul_le_mul_left 3 (sub_mono A d _ _ l)
  have m3 := Nat.mul_le_mul_left 2 (add_mono A d _ _ l)
  have m4 := scale_mono A d _ _ l
  have m5 := Nat.mul_le_mul_left (16*(A+1)) (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) 2)
  have w : 2*W+1≤2*W'+1 := by omega
  have m6 := Nat.mul_le_mul_left 2 (map_mono A d _ _ _ _ (Nat.add_le_add_right l 1) w)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add m1 m2) m3) m4) m5) m6) _

private theorem branch_mono (A : ℕ) (low : Word) (W t W' t' : ℕ) (hw : W≤W') (ht : t≤t') :
    branchPrice A low W t≤branchPrice A low W' t' := by
  let d := low.length
  have r : branchWidth W≤branchWidth W' := by unfold branchWidth; omega
  have w := Nat.add_le_add_right hw 1
  have a := multiply_mono A d (mass low).size (1+mass low).size _ _ _ _ hw hw
  have b := sub_mono A d _ _ hw
  have c := map_mono A d _ 4 _ 4 w le_rfl
  have e := Nat.add_le_add_left
    (Nat.mul_le_mul ht (Nat.add_le_add_right (step_mono A low W W' hw) (A+1))) (A+1)
  have f := map_mono A d _ _ _ _ w w
  have g := scale_mono A d _ _ r
  have j := add_mono A d _ _ r
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add a b) c) e) f) g) j

private theorem seeds_mono (A : ℕ) (low : Word) (U W t U' W' t' : ℕ)
    (hu : U≤U') (hw : W≤W') (ht : t≤t') :
    seedPrice A low U W t≤seedPrice A low U' W' t' := by
  let d := low.length
  have r : branchWidth W≤branchWidth W' := by unfold branchWidth; omega
  have a := check_mono A low U U' hu
  have b := branch_mono A low W t W' t' hw ht
  have c := multiply_mono A d (mass low).size (1+mass low).size _ _ _ _ r r
  have e : comparisonPrice A d (2*branchWidth W+shiftWidth low) U≤
      comparisonPrice A d (2*branchWidth W'+shiftWidth low) U' := by
    have total : 2*branchWidth W+shiftWidth low+U+3≤2*branchWidth W'+shiftWidth low+U'+3 := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ total)) _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) e) _

def heightLimit (low : Word) (pBits : ℕ) : ℕ :=
  low.length.size+pBits+low.length*((1+mass low).size+(1+(1+mass low)).size)+6

def targetLimit (low : Word) (pBits : ℕ) : ℕ := 2*derivativeWidth low+2*shiftWidth low+pBits
def seedLimit (low : Word) (pBits : ℕ) : ℕ := max 2 (max low.length.size (targetLimit low pBits))

def liftLimit (low : Word) (pBits : ℕ) : ℕ :=
  max (low.length.size+2*heightLimit low pBits+2)
    (2*seedLimit low pBits+shiftWidth low+2)

theorem lift_limit (low p : Word) (pBits : ℕ) (h : (mass p).size≤pBits) :
    liftWidth low p≤liftLimit low pBits := by
  unfold liftWidth liftLimit heightWidth heightLimit seedWidth seedLimit targetWidth targetLimit
  gcongr

def targetCeiling (A : ℕ) (low : Word) (pBits : ℕ) : ℕ :=
  let d := low.length
  let w := derivativeWidth low
  let v := (mass low).size
  multiplyTicks A d v w w (1+mass low).size+
    multiplyTicks A d v (2*w+shiftWidth low) pBits (1+mass low).size+
    32*(A+1)*(d+1)^2*(v+1)*(d.size+1)

def rootCeiling (A : ℕ) (low : Word) (pBits : ℕ) : ℕ :=
  let d := low.length
  let U := seedLimit low pBits
  let W := liftLimit low pBits
  let H := heightLimit low pBits
  targetCeiling A low pBits+
    (2^d+1)^3*(seedPrice A low U W H.size+32*(A+1)*(d+1)^2)+
    128*(A+1)*(d+1)^3*(H+1)^2

theorem root_ceiling (A : ℕ) (low p : Word) (pBits : ℕ) (h : (mass p).size≤pBits) :
    recoverPrice A low p≤rootCeiling A low pBits := by
  have hH : heightWidth low p≤heightLimit low pBits := by unfold heightWidth heightLimit; gcongr
  have hU : seedWidth low p≤seedLimit low pBits := by
    unfold seedWidth seedLimit targetWidth targetLimit
    gcongr
  have hW := lift_limit low p pBits h
  have t := (rounds_bits low p).trans (Nat.size_le_size hH)
  have target : targetPrice A low p≤targetCeiling A low pBits := by
    unfold targetPrice targetCeiling
    dsimp only
    exact Nat.add_le_add_right (Nat.add_le_add_left (multiply_mono _ _ _ _ _ _ _ _ le_rfl h) _) _
  have seeds := seeds_mono A low _ _ _ _ _ _ hU hW t
  change targetPrice A low p+(2^low.length+1)^3*(seedPrice A low (seedWidth low p) (liftWidth low p)
    (LiteralPublicSquare.rounds low p)+32*(A+1)*(low.length+1)^2)+
        128*(A+1)*(low.length+1)^3*(heightWidth low p+1)^2≤_
  unfold rootCeiling
  dsimp only
  gcongr

def answerCeiling (A N : ℕ) (low : Word) (pBits vBits : ℕ) : ℕ :=
  let d := low.length
  evaluationPrice A N (d+1) (mass low+1).size+
    (evaluationPrice A N d (derivativeWidth low)+evaluationPrice A N d vBits+
      (2*guardPrice A N+(rootCeiling A low pBits+
        evaluationPrice A N d (branchWidth (liftLimit low pBits))+
        2*inversePrice A N+2*unitTicks A N))+derivativePrice A low)+
    (d+1)*(A+1)+unitTicks A N

theorem answer_ceiling {N : ℕ} [NeZero N] (A : ℕ) (low p v : Word) (m : ZMod N)
    (pBits vBits : ℕ) (pos : 0<low.length) (pLength : p.length≤low.length) (vLength : v.length≤low.length)
    (hp : (mass p).size≤pBits) (hv : (mass v).size≤vBits) :
    (answerRun A low p v m).2≤answerCeiling A N low pBits vBits := by
  refine (answer_bound A low p v m pos pLength vLength).trans ?_
  have roots := root_ceiling A low p pBits hp
  have width := lift_limit low p pBits hp
  unfold answerPrice answerCeiling finishingPrice evaluationPrice branchWidth
  dsimp only
  gcongr

end BitPublicFieldReserve

set_option linter.hashCommand false in
#print axioms BitPublicFieldReserve.answer_ceiling
