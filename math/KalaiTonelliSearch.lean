module

public import KalaiTonelli
public import KalaiFactoredBits
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section

/-! Astra 6.2. The actual fair-bit search for a nonzero quadratic
nonresidue at an odd prime. -/

namespace KalaiTonelliSearch
open KalaiTonelli KalaiFactoredBits Finset
open scoped BigOperators

/-- Euler's nonresidue test, executed by binary powering. -/
def good {p : ℕ} [Fact p.Prime] (z : ZMod p) : Prop := fastPow z (p / 2) = -1

instance goodDecidable {p : ℕ} [Fact p.Prime] (z : ZMod p) : Decidable (good z) :=
  inferInstanceAs (Decidable (fastPow z (p / 2) = -1))

private theorem not_one_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (-1 : ZMod p) ≠ 1 := by
  intro h
  have hz : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination -h
  have hp : p.Prime := Fact.out
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
  exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)

theorem good_iff_nonsquare {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (z : ZMod p) :
    good z ↔ ¬IsSquare z := by
  by_cases hn : z = 0
  · subst z
    have hpos : 0 < p/2 := Nat.div_pos (Fact.out : p.Prime).two_le (by decide)
    simp [good, fast_pow, zero_pow hpos.ne']
  · constructor
    · intro hg hs
      exact not_one_eq_neg_one hp2 (hg.symm.trans ((euler_unit hn).mpr hs))
    · exact nonresidue_euler hn

theorem good_nonzero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {z : ZMod p} (h : good z) :
    z ≠ 0 := by
  intro h0
  subst z
  exact (good_iff_nonsquare hp2 0).mp h ⟨0, by simp⟩

/-- Convert the zero-based uniformly selected index to the corresponding
nonzero residue, using no rejection at zero. -/
def nonzeroAt (p : ℕ) [Fact p.Prime] (i : Fin (p-1)) : {z : ZMod p // z ≠ 0} := by
  have hi : i.val + 1 < p := by have h := i.isLt; omega
  refine ⟨(i.val+1 : ℕ), fun h => ?_⟩
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_zero] at he
  omega

theorem nonzero_bijective (p : ℕ) [Fact p.Prime] : Function.Bijective (nonzeroAt p) := by
  have hb (i : Fin (p-1)) : i.val + 1 < p := by have h := i.isLt; omega
  have hv (i : Fin (p-1)) : (nonzeroAt p i).val.val = i.val + 1 :=
    ZMod.val_natCast_of_lt (hb i)
  refine ⟨?_, ?_⟩
  · intro i j h
    have h' := congrArg (fun z : {z : ZMod p // z ≠ 0} => z.val.val) h
    change (nonzeroAt p i).val.val = (nonzeroAt p j).val.val at h'
    rw [hv, hv] at h'
    exact Fin.ext (by omega)
  · intro z
    have hlt := z.val.val_lt
    have hp : 0 < z.val.val := by
      by_contra! h0
      apply z.property
      have h := ZMod.natCast_zmod_val z.val
      rw [show z.val.val = 0 by omega, Nat.cast_zero] at h
      exact h.symm
    refine ⟨⟨z.val.val-1, by omega⟩, Subtype.ext (ZMod.val_injective _ ?_)⟩
    rw [hv]
    change z.val.val - 1 + 1 = z.val.val
    omega

/-- Calculate the acceptance density of the literal Euler gate, among
the actual nonzero residue indices. -/
theorem good_residue_count (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * ((univ : Finset (ZMod p)).filter good).card = p - 1 := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hsum := quadraticChar_sum_zero (F := ZMod p) hchar
  have formula (z : ZMod p) :
      quadraticChar (ZMod p) z = (if z ≠ 0 then 1 else 0) - (if good z then 2 else 0) := by
    by_cases hz : z = 0
    · subst z
      have hg : ¬good (0 : ZMod p) := fun h => good_nonzero hp2 h rfl
      simp [hg]
    · by_cases hg : good z
      · have hq := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).mpr
          ((good_iff_nonsquare hp2 z).mp hg)
        rw [hq]
        norm_num [hz, hg]
      · have ha : IsSquare z := by
          by_contra! hs
          exact hg ((good_iff_nonsquare hp2 z).mpr hs)
        rw [(quadraticChar_one_iff_isSquare (F := ZMod p) hz).mpr ha]
        simp [hz, hg]
  simp_rw [formula] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
    nsmul_eq_mul, mul_one, mul_zero, zero_mul, add_zero] at hsum
  have hsize : ((univ : Finset (ZMod p)).filter (fun x => x ≠ 0)).card = p - 1 := by
    rw [show ((univ : Finset (ZMod p)).filter (fun x => x ≠ 0)) = univ.erase 0 by ext x; simp,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hsize] at hsum
  change ((p-1 : ℕ) : ℤ) - (((univ : Finset (ZMod p)).filter good).card : ℤ) * 2 = 0 at hsum
  exact_mod_cast (show (2:ℤ) * (((univ : Finset (ZMod p)).filter good).card : ℤ) =
    ((p-1 : ℕ) : ℤ) by linarith only [hsum])

theorem good_index_count (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * ((univ : Finset (Fin (p-1))).filter (fun i => good (nonzeroAt p i).val)).card = p - 1 := by
  have hcard : ((univ : Finset (Fin (p-1))).filter (fun i => good (nonzeroAt p i).val)).card =
      ((univ : Finset (ZMod p)).filter good).card := by
    apply Finset.card_bij (fun i _ => (nonzeroAt p i).val)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · intro i _ j _ h
      exact (nonzero_bijective p).1 (Subtype.ext h)
    · intro z hz
      have hgood := (mem_filter.mp hz).2
      obtain ⟨i, hi⟩ := (nonzero_bijective p).2 ⟨z, good_nonzero hp2 hgood⟩
      have he := congrArg Subtype.val hi
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, he ▸ hgood⟩, he⟩
  rw [hcard]
  exact good_residue_count p hp2

/-- Search the actual binary tape for a uniformly selected nonzero
residue passing Euler's test. Both loops retain the unread cursor. -/
def search (p : ℕ) [Fact p.Prime] (blocks : ℕ) : ℕ → List Bool → Option (ZMod p) × List Bool
  | 0, bits => (none, bits)
  | trials+1, bits =>
    let r := readIndex (p-1) blocks bits
    match r.value with
    | none => (none, r.remaining)
    | some i =>
      let z : ZMod p := (i+1 : ℕ)
      if good z then (some z, r.remaining) else search p blocks trials r.remaining

theorem search_good (p : ℕ) [Fact p.Prime] (blocks trials : ℕ) (bits : List Bool) {z : ZMod p}
    (h : (search p blocks trials bits).1 = some z) : good z := by
  induction trials generalizing bits with
  | zero => simp [search] at h
  | succ trials ih =>
    cases he : readIndex (p-1) blocks bits with
    | mk opt tail charges =>
      cases opt with
      | none => simp [search, he] at h
      | some i =>
        by_cases hg : good ((i+1 : ℕ) : ZMod p)
        · simp only [search, he, if_pos hg, Option.some.injEq] at h
          exact h ▸ hg
        · apply ih tail
          simpa only [search, he, if_neg hg] using h

noncomputable def successMass (p : ℕ) [Fact p.Prime] : ℝ :=
  (((univ : Finset (Fin (p-1))).filter (fun i => good (nonzeroAt p i).val)).card : ℝ) /
    ((p-1 : ℕ) : ℝ)

theorem success_mass (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : successMass p = 1/2 := by
  have hc : (2:ℝ) *
      (((univ : Finset (Fin (p-1))).filter (fun i => good (nonzeroAt p i).val)).card : ℝ) =
      ((p-1 : ℕ) : ℝ) := by exact_mod_cast good_index_count p hp2
  have hp : 0 < p-1 := by have h := (Fact.out : p.Prime).two_le; omega
  unfold successMass
  field_simp [Nat.cast_ne_zero.mpr hp.ne']
  linarith

theorem expected_search_trials (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    HasSum (fun j : ℕ => (1 - successMass p) ^ j) 2 := by
  rw [success_mass p hp2, show 1 - (1/2 : ℝ) = 1/2 by norm_num]
  have h := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1)
  rwa [show (1 - (1/2 : ℝ))⁻¹ = 2 by norm_num] at h

theorem returned_index_mass (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin (p-1)) :
    HasSum (fun j : ℕ => (1 - successMass p) ^ j *
      (if good (nonzeroAt p i).val then 1 / ((p-1 : ℕ) : ℝ) else 0))
      (if good (nonzeroAt p i).val then 2 / ((p-1 : ℕ) : ℝ) else 0) := by
  have h := (expected_search_trials p hp2).mul_right
    (if good (nonzeroAt p i).val then 1 / ((p-1 : ℕ) : ℝ) else 0)
  by_cases hi : good (nonzeroAt p i).val
  · simpa only [ite_eq_left hi, div_eq_mul_inv, one_mul] using h
  · simpa [hi] using h

theorem found_unit_bijective (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (D : ℤ) (hD : ¬(p : ℤ) ∣ D) (ha : IsSquare (D : ZMod p)) (k blocks trials : ℕ)
    (bits : List Bool) {z : ZMod p} (found : (search p blocks trials bits).1 = some z) :
    ∃ f : Bool → KalaiRootCRT.ModularRoot D (p ^ (k+1)),
      Function.Bijective f ∧ ∀ b, sampleUnit p hp2 D hD z k b = some (f b) := by
  have hg := search_good p blocks trials bits found
  exact sample_unit_bijective p hp2 D hD z k ha (good_nonzero hp2 hg)
    ((good_iff_nonsquare hp2 z).mp hg)


/-- Run Euler's test for the unit right side, draw the actual nonresidue
from the tape, then use its next unread bit as the root sign. -/
def sampleUnitTape (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (D : ℤ) (hD : ¬(p : ℤ) ∣ D) (k blocks trials : ℕ) (bits : List Bool) :
    Option (KalaiRootCRT.ModularRoot D (p ^ (k+1))) × List Bool :=
  if fastPow (D : ZMod p) (p/2) = 1 then
    match search p blocks trials bits with
    | (some z, sign :: tail) => (sampleUnit p hp2 D hD z k sign, tail)
    | (_, tail) => (none, tail)
  else (none, bits)

theorem sample_unit_tape {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ) (hD : ¬(p : ℤ) ∣ D)
    (ha : IsSquare (D : ZMod p)) (k blocks trials : ℕ) (bits tail : List Bool) {z : ZMod p}
    {b : Bool} (found : search p blocks trials bits = (some z, b :: tail)) :
    ∃ f : Bool → KalaiRootCRT.ModularRoot D (p ^ (k+1)),
      Function.Bijective f ∧ sampleUnitTape p hp2 D hD k blocks trials bits = (some (f b), tail) := by
  have hD' : (D : ZMod p) ≠ 0 := fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
  have ht := (euler_unit hD').mpr ha
  obtain ⟨f, hf, hw⟩ := found_unit_bijective p hp2 D hD ha k blocks trials bits
    (congrArg Prod.fst found)
  exact ⟨f, hf, by simp [sampleUnitTape, ht, found, hw b]⟩

section Example
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def trialBits : List Bool := [false,false,false,false, false,false,true,false, false, true,false]

example : search 17 1 2 trialBits = (some 3, [false,true,false]) := by decide
example : let r := sampleUnitTape 17 (by decide) 13 (by decide) 1 1 2 trialBits
    (r.1.map (fun w => w.val.val), r.2) = (some 59, [true,false]) := by decide +kernel
end Example


end KalaiTonelliSearch

#print axioms KalaiTonelliSearch.good_index_count

#print axioms KalaiTonelliSearch.expected_search_trials
#print axioms KalaiTonelliSearch.returned_index_mass
#print axioms KalaiTonelliSearch.found_unit_bijective

#print axioms KalaiTonelliSearch.sample_unit_tape
