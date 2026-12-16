module

public import AuxiliaryGridMoment

@[expose] public section

/-! Astra 6.2. Exceptional addresses for the actual rectangular grid, before any word is read. -/
noncomputable section
namespace AuxiliaryRationalGridException
open Finset Real FifthIncoming IntegerInputScales AuxiliaryOriginalMoment AuxiliaryGridMoment
open scoped BigOperators Classical

def bad {q : ℕ} (p y j M V Q : ℕ) (t : ℕ×ZMod q) : ℝ :=
  if ∃i∈range j,∃k∈range j,
    1048578*AuxiliaryTaggedPopulation.reference q p y M V/(j:ℝ)^2 < cellSize q p y j M V Q i k t then 1 else 0

theorem finite {q p y j M V : ℕ} [NeZero q] {C fee : ℝ} (jp : 0<j)
    (mp : 0<AuxiliaryTaggedPopulation.reference q p y M V)
    (caps : ∀Q∈fieldPrimes M,∀t∈AuxiliaryTaggedEnergy.labels q M Q,∀i∈range j,∀k∈range j,
      cellSize q p y j M V Q i k t≤1048577*AuxiliaryTaggedPopulation.reference q p y M V/(j:ℝ)^2+
        AuxiliaryTaggedGrid.error C q p y j M V Q i k t)
    (energy : avg q M (fun Q t=>∑i∈range j,∑k∈range j,(AuxiliaryTaggedGrid.error C q p y j M V Q i k t)^2)≤
      fee*(AuxiliaryTaggedPopulation.reference q p y M V)^2/(j:ℝ)^4) :
    avg q M (bad (q:=q) p y j M V)≤fee := by
  let m:=AuxiliaryTaggedPopulation.reference q p y M V
  let v:=m/(j:ℝ)^2
  have jr : 0<(j:ℝ):=Nat.cast_pos.mpr jp
  have vp : 0<v:=div_pos mp (sq_pos_of_pos jr)
  have per (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈AuxiliaryTaggedEnergy.labels q M Q) :
      v^2*bad p y j M V Q t≤∑i∈range j,∑k∈range j,(AuxiliaryTaggedGrid.error C q p y j M V Q i k t)^2 := by
    unfold bad
    split
    next h =>
      obtain ⟨i,hi,k,hk,raised⟩:=h
      let E:=AuxiliaryTaggedGrid.error C q p y j M V Q
      have b:=caps Q hQ t ht i hi k hk
      have ee : v≤E i k t := by
        change 1048578*m/(j:ℝ)^2<_ at raised
        change _≤1048577*m/(j:ℝ)^2+E i k t at b
        rw [mul_div_assoc] at b raised
        change 1048578*v<_ at raised
        change _≤1048577*v+E i k t at b
        linarith only [b,raised]
      have one:=Finset.single_le_sum (s:=range j) (f:=fun u=>(E i u t)^2) (fun u _=>sq_nonneg _) hk
      have two:=Finset.single_le_sum (s:=range j) (f:=fun u=>∑w∈range j,(E u w t)^2)
        (fun u _=>sum_nonneg (fun _ _=>sq_nonneg _)) hi
      rw [mul_one]
      exact (pow_le_pow_left₀ vp.le ee 2).trans (one.trans two)
    next _ =>
      rw [mul_zero]
      exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sq_nonneg _))
  have b:=(avgMono per).trans energy
  rw [avgScale] at b
  apply le_of_mul_le_mul_left (a:=v^2) _ (sq_pos_of_pos vp)
  exact b.trans_eq (by dsimp only [v,m];ring)

end AuxiliaryRationalGridException
set_option linter.hashCommand false in
#print axioms AuxiliaryRationalGridException.finite
