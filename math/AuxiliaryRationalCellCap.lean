module

public import AuxiliaryClosePairs

@[expose] public section

/-! Astra 6.2. A deterministic cell bound for tagged rational points at a fixed address. -/
noncomputable section
namespace AuxiliaryRationalCellCap
open Finset Real FifthIncoming FifthOwnRationalPopulation IntegerInputScales
open scoped Classical BigOperators

theorem pairs {N q p y M V Q : ℕ} {m C : ℝ} (pp : 0<p) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q)
    (hr : t.1∈offsets M) (vp : 0<V) (jp : 0<mesh N)
    (cells : ∀i∈range (mesh N),∀k∈range (mesh N),
      AuxiliaryGridMoment.cellSize q p y (mesh N) M V Q i k t≤C*m/(mesh N:ℝ)^2) :
    AuxiliaryClosePairs.count N q p y M V Q t≤(13*C^2)*m^2/(mesh N:ℝ) := by
  let j:=mesh N
  let κ:=C*m/(j:ℝ)^2
  have grid:=AuxiliaryClosePairs.physical (N:=N) (q:=q) (p:=p) (y:=y) pp hQ t hr vp jp
  have sq : (∑i∈range j,∑k∈range j,(AuxiliaryGridMoment.cellSize q p y j M V Q i k t)^2)≤
      ∑_i∈range j,∑_k∈range j,κ^2 :=
    sum_le_sum (fun i hi=>sum_le_sum (fun k hk=>pow_le_pow_left₀ (Nat.cast_nonneg _) (cells i hi k hk) 2))
  have jpos : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have priced:=mul_le_mul_of_nonneg_left sq (show (0:ℝ)≤13*(j:ℝ) by positivity)
  refine grid.trans (priced.trans_eq ?_)
  simp only [sum_const,card_range,nsmul_eq_mul]
  dsimp only [κ]
  change _=(13*C^2)*m^2/(j:ℝ)
  field_simp [jpos.ne'] <;> ring

theorem weaken {N : ℕ} {L m : ℝ} (jp : 1≤mesh N) (L0 : 0≤L) :
    L*m^2/(mesh N:ℝ)≤L*m^2/sqrt (mesh N:ℝ) := by
  have j1 : (1:ℝ)≤mesh N := by exact_mod_cast jp
  have sp:=sqrt_pos.mpr (zero_lt_one.trans_le j1)
  apply div_le_div_of_nonneg_left (mul_nonneg L0 (sq_nonneg _)) sp
  rw [Real.sqrt_le_iff]
  exact ⟨zero_le_one.trans j1,by nlinarith only [mul_nonneg (sub_nonneg.mpr j1) (zero_le_one.trans j1)]⟩

end AuxiliaryRationalCellCap
set_option linter.hashCommand false in
#print axioms AuxiliaryRationalCellCap.pairs
