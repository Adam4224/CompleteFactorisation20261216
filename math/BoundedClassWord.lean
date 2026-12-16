module

public import BoundedRootWord
public import BoundedRectangleWord
import all KalaiOuterAcceptance
import all NativeClassProposal

@[expose] public section

/-! Astra 6.2. The printed integer word length is sufficient on every tape
of the actual full class sampler, including rejected intervals and roots. -/
noncomputable section
namespace BoundedClassWord
open FairCursorLaw BoundedNativeWord KalaiFactoredBits KalaiLocalRootProgram KalaiLocalRootCRT
open KalaiClassLaw LiteralCRTAtoms LiteralRectangleFront CarriedCoefficientLength
open KalaiPhysicalFilter
open KalaiBinaryClassCursor (Limits)
open private join_native from NativeClassProposal

theorem thin (s m b : ℕ) (p : Cursor (Option α)) {z : ℕ} (next : Local p z) :
    Local (FairRootThinning.physical s m b p) (b*Nat.clog 2 m+z) := by
  let ind : Cursor (Option ℕ) := fun w=>((readIndex m b w).value,(readIndex m b w).remaining)
  let cont : Option ℕ→Cursor (Option α) := fun v=>match v with
    | none=>pureValue none | some i=>if i<s then p else pureValue none
  have same : FairRootThinning.physical s m b p = chain ind cont := by
    funext w
    rw [FairRootThinning.physical,←readIndex_asCoin]
    cases h : readIndex m b w with
    | mk opt tail used=>
      cases opt with
      | none=>simp [ind,cont,chain,pureValue,asCoin,h]
      | some i=>by_cases valid : i<s <;> simp [ind,cont,chain,pureValue,asCoin,h,valid]
  rw [same]
  apply chain_of_reached ind cont (certified ind (FairKalaiIndex.choose m b) _ (FairKalaiIndex.concrete m b))
  intro w _
  cases (ind w).1 with
  | none=>exact increase (BoundedNativeWord.pure none) (Nat.zero_le _)
  | some i=>
    by_cases pos : i<s
    · simpa [cont,pos] using next
    · simpa [cont,pos] using increase (BoundedNativeWord.pure (none : Option α)) (Nat.zero_le z)

def rootBudget (K b t : ℕ) := b*(K^2*(t+1)+4*K+2)

theorem root (N K : ℕ) (L : Limits) (p : Packed) (capK : cap N≤2^K) :
    Local (NativeClassProposal.root N L p) (rootBudget K L.blocks L.trials) := by
  let fs:=primes p
  let ms:=moduli fs
  let b:=L.blocks
  let t:=L.trials
  let D:=disc N
  have cop:=CarriedCoefficientLength.cop p
  change Local (KalaiLocalRootCRT.run N fs cop b t) _
  by_cases hi : modulus ms≤cap N
  · have size:=hi.trans capK
    have nle : fs.length≤K:=CarriedCoefficientLength.bound p K ((CarriedCoefficientLength.product p) ▸ size)
    let f : Tables D ms→Cursor (Option (Reduced N)) := fun c=>
      FairRootThinning.physical (sizeProduct D ms c) (4*carriedWeight fs) b
        (fun w=>((chooseAll b ms c w).1.bind (output N ms cop),(chooseAll b ms c w).2))
    have first :=BoundedRootWord.tables D K b t fs size
    have more (c : Tables D ms) : Local (f c) (b*(4*K+2)+ms.length*(b*K)) := by
      have ix:=BoundedRootWord.indices D K b ms c size (moduli_positive fs)
      have full:=thin (sizeProduct D ms c) (4*carriedWeight fs) b _
        (BoundedNativeWord.map _ ix (fun z=>z.bind (output N ms cop)))
      apply increase full
      rw [carried_weight fs cop]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (KalaiSamplerCost.coin_bits (modulus_positive fs) size)) _
    have eq : KalaiLocalRootCRT.run N fs cop b t =
          chain (prepareAll D b t fs) (fun z=>z.elim (pureValue none) f) := by
      funext w
      cases h : prepareAll D b t fs w with
      | mk z rest=>
        cases z with
        | none=>simp only [KalaiLocalRootCRT.run,if_pos (show modulus (moduli fs)≤cap N from hi),show prepareAll (disc N) b t fs w=(none,rest) from h,chain,h,Option.elim,pureValue]
        | some c=>
          change (if _ then _ else _) = _
          simp only [KalaiLocalRootCRT.run,hi,if_pos,show prepareAll (disc N) b t fs w=(some c,rest) from h,
            chain,h,Option.elim,f,FairRootThinning.physical,D,ms,output]
          rfl
    rw [eq]
    have body :=chain_of_reached (prepareAll D b t fs) (fun z=>z.elim (pureValue none) f) first
      (b:=b*(4*K+2)+ms.length*(b*K)) (by
        intro w _
        cases (prepareAll D b t fs w).1 with
        | none=>exact increase (BoundedNativeWord.pure none) (Nat.zero_le _)
        | some c=>exact more c)
    apply increase body
    change fs.length*(t*(b*K))+(b*(4*K+2)+(moduli fs).length*(b*K))≤_
    rw [LiteralRootPhase.length_eq]
    refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ nle)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ nle) _)) (le_of_eq ?_)
    unfold rootBudget;ring
  · have eq : KalaiLocalRootCRT.run N fs cop b t=pureValue none := by
      funext w
      unfold KalaiLocalRootCRT.run
      rw [if_neg (show ¬modulus (moduli fs)≤cap N from hi)]
      rfl
    rw [eq];exact increase (BoundedNativeWord.pure none) (Nat.zero_le _)

def horizon (K : ℕ) (L : Limits) :=
  L.outer*L.blocks*(Nat.clog 2 (KalaiDyadicProposal.labels K).card+
    3*L.inner*(L.chain+1)*(K+1)+(K+1)+K^2*(L.trials+1)+4*K+2)

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (L : Limits) :
    Local (KalaiBinaryClassCursor.accepted rh grh N L) (horizon (KalaiOuterAcceptance.scale N) L) := by
  let K:=KalaiOuterAcceptance.scale N
  have hK:=KalaiOuterAcceptance.scale_covers N
  have proposal : Local (KalaiBinaryClassCursor.propose rh grh N L)
      (BoundedRectangleWord.labelBudget K L.blocks+BoundedRectangleWord.rectangleBudget K L+rootBudget K L.blocks L.trials) := by
    rw [join_native]
    exact optional _ _ (BoundedRectangleWord.prefix rh grh K L) (fun _ _ z _=>root N K L z.2 hK)
  have all:=BoundedNativeWord.retry _ proposal L.outer
  convert all using 1 <;> try rfl
  unfold horizon BoundedRectangleWord.labelBudget BoundedRectangleWord.rectangleBudget rootBudget
  dsimp only [K];ring

/-- A polynomial in K and r majorizes the bit horizon, including each retry cap. -/
def polynomial (K r : ℕ) : ℕ :=
  let t:=(2*(K+2)+r)*(2*(2+(K+2)))
  let I:=4*(r+1)*(K+2)^4
  let n:=896*(r+1)*(K+1)^3
  n*(t+1+r)*((K+1)^2+3*I*(t+1)*(K+1)+(K+1)+K^2*(r+1)+4*K+2)

open private labels_card_upper from KalaiOuterAcceptance
theorem budget (K r : ℕ) :
    horizon K (PhysicalRectangleRatio.limits K r (ClassSamplerPrecision.count K r))≤polynomial K r := by
  let t:=(2*(K+2)+r)*(2*(2+(K+2)))
  have visits : FairKalaiRelativeAtoms.visits (2^(K+1)) r=t := by
    simp only [FairKalaiRelativeAtoms.visits,FairKalaiRelativeAtoms.repetitions,
      FairKalaiPolynomialPrecision.blockLength,Nat.size_pow,t]
    ring
  have bits : FairKalaiRelativeAtoms.blocks (2^(K+1)) r≤t+1+r := by
    rw [FairKalaiRelativeAtoms.blocks,visits]
    exact Nat.add_le_add_right (Nat.size_le.mpr (Nat.lt_two_pow_self (n := _))) _
  have labels : Nat.clog 2 (KalaiDyadicProposal.labels K).card≤(K+1)^2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1<(2:ℕ))).mpr
      ((labels_card_upper K).trans (Nat.lt_two_pow_self (n := _)).le)
  dsimp only [horizon,PhysicalRectangleRatio.limits,polynomial]
  rw [visits]
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ bits)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right labels _) _) _) _) _

end BoundedClassWord
set_option linter.hashCommand false in
#print axioms BoundedClassWord.actual
