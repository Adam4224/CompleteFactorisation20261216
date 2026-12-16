module

public import PhysicalStripRank
public import SmallFactorFairBlocks
public import NativeLiteralPrimeTest

@[expose] public section

/-! Astra 6.2. The width of a fair proposal rank can be computed from four
signed Euclidean floor sums at a supported field. Its type records the
finite population size, which is erased from the supported branch. -/
namespace ReachedStripDigit
open FairStoppedSuffix FairStoppedSuffix.Reader
open FifthIncoming (fieldPrimes offsets)
open FifthChildRationalPopulation (rawBox)

def guard (q M V Q r : ℕ) : Bool :=
  decide (0<q ∧ 3*M/4<Q ∧ Q≤M ∧ M/2<r ∧ r≤3*M/4 ∧
    PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V) && NativeLiteralPrimeTest.test Q

theorem ready (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {q M V Q r : ℕ} :
    guard q M V Q r=true ↔ 0<q ∧ Q∈fieldPrimes M ∧ r∈offsets M ∧
      PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V := by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq,NativeLiteralPrimeTest.correct rh grh,
    fieldPrimes,offsets,Finset.mem_filter,Finset.mem_Ioc]
  tauto

def population (q M V Q r slope : ℕ) : ℕ :=
  PhysicalStripPrefix.count q M V Q r slope (PhysicalStripPrefix.length V)

noncomputable def supported {q M V Q r size : ℕ} (s : ZMod q) (countEq : population q M V Q r s.val=size) :
    Reader (Fin (2^(size-1).size)) :=
  countEq ▸ SmallFactorFairBlocks.digit ((population q M V Q r s.val)-1).size

theorem supported_eq {q M V Q r size : ℕ} (s : ZMod q) (hit : population q M V Q r s.val=size) :
    supported s hit=SmallFactorFairBlocks.digit (size-1).size := by subst size; rfl

noncomputable def read {q M V Q r size : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (s : ZMod q) (shape : (rawBox q M V Q r s).card=size) : Reader (Fin (2^(size-1).size)) :=
  if ok : guard q M V Q r=true then
    let h := (ready rh grh).mp ok
    supported s ((PhysicalStripRank.fullCount s h.1 h.2.1 h.2.2.1 h.2.2.2).trans shape)
  else shape ▸ SmallFactorFairBlocks.digit ((rawBox q M V Q r s).card-1).size

theorem exact_read {q M V Q r size : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (s : ZMod q) (shape : (rawBox q M V Q r s).card=size) :
    read rh grh s shape=SmallFactorFairBlocks.digit (size-1).size := by
  subst size
  unfold read
  split
  · apply supported_eq
  · rfl

end ReachedStripDigit
