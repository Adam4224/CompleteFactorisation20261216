module

public import AuxiliaryExecutionWork

@[expose] public section

/-! Astra 6.2. The exact length of the printed auxiliary schedule bounds the
whole depth-first execution uniformly, irrespective of correctness events. -/
noncomputable section
namespace AuxiliaryPrintedWork
open Finset
open AuxiliaryExecutedTree AuxiliaryExecutedFrame
open AuxiliaryExecutedCounters AuxiliaryExecutionWork
open AuxiliaryPrintedProfile AuxiliaryPrintedFieldSupply
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

def internalWork {n : ℕ} (g : Calls→ℕ) (N Q r : ℕ) (F : FieldIncidences.Form n) (bad : ℤ) :
    (rows : List Row)→Key N→FamilyTape N Q r rows→ℕ
  | [],_,_ => 0
  | R::rows,k,bits =>
    if k.1.val≤parentCap R N then
      if k.1.val≤childCap R N then
        internalWork g N Q r F bad rows k bits.1
      else
        frameWork g N R (pointMode k) Q r (searchDomain N Q r R (pointMode k)) F bad
          (descend N Q r F bad rows)
          (fun q s t=>if h:q∈AuxiliaryCleanTape.children first N then
            internalWork g N Q r F bad rows ⟨⟨q,h⟩,s⟩ t else 0) (bits.2 k)
    else 0

def descendantWork {n : ℕ} (g : Calls→ℕ) (N Q r : ℕ) (F : FieldIncidences.Form n) (bad : ℤ)
    (rows : List Row) (q : ℕ) (s : ZMod q) (bits : FamilyTape N Q r rows) : ℕ :=
  if h:q∈AuxiliaryCleanTape.children first N then
    internalWork g N Q r F bad rows ⟨⟨q,h⟩,s⟩ bits
  else 0

private theorem descendantBound {n : ℕ} (g : Calls→ℕ) (N Q r : ℕ) (F : FieldIncidences.Form n)
    (bad : ℤ) (rows : List Row) (bound : ℕ)
    (limited : ∀k t,internalWork g N Q r F bad rows k t≤bound)
    (q : ℕ) (s : ZMod q) (bits : FamilyTape N Q r rows) :
    descendantWork g N Q r F bad rows q s bits≤bound := by
  by_cases h : q∈AuxiliaryCleanTape.children first N
  · exact (dif_pos h).le.trans (limited ⟨⟨q,h⟩,s⟩ bits)
  · exact (dif_neg h).le.trans (Nat.zero_le _)

private theorem grow (one B d : ℕ) : one+B*(one*(1+B)^d)≤one*(1+B)^(d+1) := by
  have onePow : 1≤(1+B)^d := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have paid := Nat.mul_le_mul_left one onePow
  simp only [Nat.mul_one] at paid
  calc
    _ ≤ one*(1+B)^d+B*(one*(1+B)^d) := Nat.add_le_add_right paid _
    _ = _ := by rw [pow_succ,Nat.mul_add,Nat.mul_one]; simp only [Nat.mul_add,Nat.mul_one]; ac_rfl

private theorem passPower (one B d : ℕ) : one*(1+B)^d≤one*(1+B)^(d+1) := by
  rw [pow_succ,Nat.mul_add,Nat.mul_one,Nat.mul_add]
  exact Nat.le_add_right _ _

theorem internal {n N Q r one : ℕ} {g : Calls→ℕ} (limit : LocalBudget N one g)
    (F : FieldIncidences.Form n) (bad : ℤ) :
    ∀rows k (bits : FamilyTape N Q r rows),
      internalWork g N Q r F bad rows k bits≤one*(1+branches N)^rows.length := by
  intro rows
  induction rows with
  | nil => intro _ _; exact Nat.zero_le _
  | cons R rows ih =>
    intro k bits
    by_cases upper : k.1.val≤parentCap R N
    · by_cases carry : k.1.val≤childCap R N
      · simp only [internalWork,if_pos upper,if_pos carry,List.length_cons]
        exact (ih k bits.1).trans (passPower one (branches N) rows.length)
      · simp only [internalWork,if_pos upper,if_neg carry,List.length_cons]
        have below := descendantBound g N Q r F bad rows (one*(1+branches N)^rows.length) ih
        exact (frameWorkBound limit R (pointMode k) Q r (searchDomain N Q r R (pointMode k)) F bad
          (descend N Q r F bad rows) (descendantWork g N Q r F bad rows) _ below (bits.2 k)).trans
            (grow one (branches N) rows.length)
    · simpa only [internalWork,if_neg upper] using (Nat.zero_le (one*(1+branches N)^(R::rows).length))

def sourceWork {n : ℕ} (g : Calls→ℕ) (N Q r p : ℕ) (F : FieldIncidences.Form n) (bad : ℤ)
    (bits : SourceTape N Q r p) : ℕ :=
  if p.Prime ∧ baseCap N<p ∧ p≤parentCap first N then
    frameWork g N first (.source p) Q r (searchDomain N Q r first (.source p)) F bad
      (descend N Q r F bad rest) (descendantWork g N Q r F bad rest) bits
  else 0

theorem source {n N Q r p one : ℕ} {g : Calls→ℕ} (limit : LocalBudget N one g)
    (F : FieldIncidences.Form n) (bad : ℤ) (bits : SourceTape N Q r p) :
    sourceWork g N Q r p F bad bits≤one*(1+branches N)^20 := by
  have length : rest.length+1=20 := by decide
  by_cases gate : p.Prime ∧ baseCap N<p ∧ p≤parentCap first N
  · rw [sourceWork,if_pos gate,←length]
    have future := descendantBound g N Q r F bad rest (one*(1+branches N)^rest.length)
      (internal limit F bad rest)
    exact (frameWorkBound limit first (.source p) Q r (searchDomain N Q r first (.source p)) F bad
      (descend N Q r F bad rest) (descendantWork g N Q r F bad rest) _ future bits).trans
        (grow one (branches N) rest.length)
  · rw [sourceWork,if_neg gate]
    exact Nat.zero_le _

theorem rawBudget (N : ℕ) :
    LocalBudget N (FifthPrintedStoppedSource.rawFromInverse (AuxiliaryStoppedQuota.inverse N) N) Calls.raw :=
  ⟨fun _ raw _ _=>raw⟩

theorem algebraicBudget (N : ℕ) :
    LocalBudget N (RoutedSourceTransaction.algebraicCap N (AuxiliaryStoppedQuota.inverse N)) Calls.algebraic :=
  ⟨fun _ _ alg _=>alg⟩

theorem candidateBudget (N : ℕ) :
    LocalBudget N (RoutedSourceTransaction.candidateCap N) Calls.candidates :=
  ⟨fun _ _ _ c=>c⟩

theorem exactCounters {n N Q r p : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) (bits : SourceTape N Q r p) :
    sourceWork Calls.raw N Q r p F bad bits≤FifthPrintedStoppedSource.rawFromInverse
        (AuxiliaryStoppedQuota.inverse N) N*(1+branches N)^20 ∧
    sourceWork Calls.algebraic N Q r p F bad bits≤RoutedSourceTransaction.algebraicCap N
        (AuxiliaryStoppedQuota.inverse N)*(1+branches N)^20 ∧
    sourceWork Calls.candidates N Q r p F bad bits≤RoutedSourceTransaction.candidateCap N*
        (1+branches N)^20 :=
  ⟨source (rawBudget N) F bad bits,source (algebraicBudget N) F bad bits,
    source (candidateBudget N) F bad bits⟩

private theorem succLeTwoPow : ∀ j : ℕ,j+1≤2^j
  | 0 => by decide
  | j+1 => by
    have before := succLeTwoPow j
    rw [pow_succ]
    omega

theorem repeatsUpper (N : ℕ) : FifthPrintedRawQuota.repeats N≤2*N.size+7 := by
  let j := N.size
  have h : 64*2^j*(j+1)≤2^(6+j+j) := by
    calc
      _ ≤ 64*2^j*2^j := Nat.mul_le_mul_left _ (succLeTwoPow j)
      _ = _ := by simp only [pow_add]; rfl
  have size := Nat.size_le_size h
  rw [Nat.size_pow] at size
  change (64*2^j*(j+1)).size≤2*j+7
  omega

theorem branchesPolynomial (N : ℕ) : 1+branches N≤1024*(N.size+1)^2 := by
  let j := N.size
  have repeatPrice : FifthPrintedRawQuota.repeats N≤7*(j+1) :=
    (repeatsUpper N).trans (by dsimp only [j]; omega)
  have main : branches N≤896*(j+1)^2 := by
    unfold branches RoutedSourceTransaction.candidateCap
    calc
      _ ≤ (j+1)*(128*(7*(j+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ repeatPrice)
      _ = _ := by ring
  have square : 1≤(j+1)^2 := Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos j))
  calc
    _ ≤ 1+896*(j+1)^2 := Nat.add_le_add_left main _
    _ ≤ 128*(j+1)^2+896*(j+1)^2 :=
      Nat.add_le_add_right (square.trans (Nat.le_mul_of_pos_left _ (by decide))) _
    _ = _ := by ring

theorem sourcePolynomial {n N Q r p one : ℕ} {g : Calls→ℕ} (limit : LocalBudget N one g)
    (F : FieldIncidences.Form n) (bad : ℤ) (bits : SourceTape N Q r p) :
    sourceWork g N Q r p F bad bits≤one*(1024*(N.size+1)^2)^20 :=
  (source limit F bad bits).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (branchesPolynomial N) _))
end AuxiliaryPrintedWork
#print axioms AuxiliaryPrintedWork.source
#print axioms AuxiliaryPrintedWork.exactCounters

#print axioms AuxiliaryPrintedWork.sourcePolynomial
