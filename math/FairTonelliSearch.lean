module

public import LiteralRectangleFront

@[expose] public section

/-! Astra 6.2. Success probability of the capped nonresidue search on its actual
fair input. Exhausting one rejection-index draw ends the search immediately. -/
namespace FairTonelliSearch

open FairStoppedSuffix FairStoppedSuffix.Reader FairKalaiIndex KalaiFactoredBits
open KalaiTonelliSearch
open scoped BigOperators

def success {α : Type*} (x : Option α) : ℝ := x.elim 0 (fun _ => 1)

theorem bounds {α : Type*} (r : Reader (Option α)) : 0 ≤ r.mean success ∧ r.mean success ≤ 1 := by
  induction r with
  | done x => cases x <;> norm_num [mean,success]
  | draw l r hl hr =>
    simp only [mean]
    exact ⟨by linarith [hl.1,hr.1],by linarith [hl.2,hr.2]⟩

def reader (p : ℕ) [Fact p.Prime] (b : ℕ) : ℕ → Reader (Option (ZMod p))
  | 0 => .done none
  | t+1 => (choose (p-1) b).bind fun z => match z with
      | none => .done none
      | some i => if KalaiTonelliSearch.good ((i+1:ℕ):ZMod p) then .done (some ((i+1:ℕ):ZMod p))
        else reader p b t

theorem concrete (p : ℕ) [Fact p.Prime] (b t : ℕ) (w : List Bool)
    (room : t*(b*Nat.clog 2 (p-1)) ≤ w.length) :
    (reader p b t).read w = some (search p b t w) := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    rw [Nat.succ_mul] at room
    rw [reader,execute_bind,FairKalaiIndex.concrete _ _ w ((Nat.le_add_left _ _).trans room)]
    cases h : readIndex (p-1) b w with
    | mk z tail charge =>
      obtain ⟨used,maxCharge⟩ := readIndex_charge (p-1) b w
      rw [h] at used maxCharge
      simp only at used maxCharge
      cases z with
      | none => simp [search,h,Reader.read]
      | some i =>
        by_cases g : KalaiTonelliSearch.good ((i+1:ℕ):ZMod p)
        · have g' : KalaiTonelliSearch.good ((i:ZMod p)+1) := by simpa only [Nat.cast_add,Nat.cast_one] using g
          simp [search,h,g',Reader.read]
        · have g' : ¬KalaiTonelliSearch.good ((i:ZMod p)+1) := by simpa only [Nat.cast_add,Nat.cast_one] using g
          simpa [search,h,g'] using ih tail (by omega)

private theorem split_sum (p : ℕ) [Fact p.Prime] (odd : p≠2) (v : ℝ) :
    (∑i ∈ Finset.range (p-1), if KalaiTonelliSearch.good ((i+1:ℕ):ZMod p) then (1:ℝ) else v)
    = ((p-1:ℕ):ℝ)/2*(1+v) := by
  classical
  let P := fun i : Fin (p-1) => KalaiTonelliSearch.good (nonzeroAt p i).val
  let A := Finset.univ.filter P
  have ac : 2*A.card=p-1 := good_index_count p odd
  have ar : (2:ℝ)*(A.card:ℝ)=((p-1:ℕ):ℝ) := by exact_mod_cast ac
  have a : (A.card:ℝ)=((p-1:ℕ):ℝ)/2 := by linarith only [ar]
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑i : Fin (p-1),if P i then (1:ℝ) else v)=_
  have term (i : Fin (p-1)) : (if P i then (1:ℝ) else v)=(if P i then 1-v else 0)+v := by
    by_cases h : P i <;> simp [h]
  simp_rw [term]
  rw [Finset.sum_add_distrib,←Finset.sum_filter]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (A.card:ℝ)*(1-v)+((p-1:ℕ):ℝ)*v=_
  rw [a];ring

theorem step (p : ℕ) [Fact p.Prime] (odd : p≠2) (b t : ℕ) :
    (reader p b (t+1)).mean success =
    cappedIndexMass (p-1) b*((p-1:ℕ):ℝ)/2*(1+(reader p b t).mean success) := by
  have hp : 1<p := (Fact.out : p.Prime).one_lt
  rw [reader,mean_bind,FairKalaiIndex.law _ (by omega) b]
  simp only [mean,success,Option.elim,pow_zero,mul_zero,add_zero]
  have branch (i : ℕ) :
      (if KalaiTonelliSearch.good ((i+1:ℕ):ZMod p) then Reader.done (some ((i+1:ℕ):ZMod p))
       else reader p b t).mean success =
       (if KalaiTonelliSearch.good ((i+1:ℕ):ZMod p) then (1:ℝ) else (reader p b t).mean success) := by
    split <;> rfl
  change cappedIndexMass (p-1) b*(∑i ∈ Finset.range (p-1), _) = _
  simp_rw [branch]
  rw [split_sum p odd];ring

/-- Truncating a valid-index draw can lose at most twice its single-call
failure, even if the search is allowed many trials. -/
theorem lower (p : ℕ) [Fact p.Prime] (odd : p≠2) (b t : ℕ) :
    1 - 2*(1/2:ℝ)^b - (1/2:ℝ)^t ≤ (reader p b t).mean success := by
  have hp1 : 1<p := (Fact.out : p.Prime).one_lt
  have mp : 0<((p-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have estimate := (FiniteKalaiDistortion.atom (p-1) b (by omega)).1
  rw [←div_eq_mul_inv,div_le_iff₀ mp] at estimate
  induction t with
  | zero =>
    simp only [reader,mean,success,Option.elim,pow_zero]
    linarith only [pow_nonneg (by norm_num : (0:ℝ)≤1/2) b]
  | succ t ih =>
    rw [step p odd,pow_succ]
    obtain ⟨nn,le⟩ := bounds (reader p b t)
    have h := mul_le_mul_of_nonneg_right estimate (add_nonneg zero_le_one nn)
    have j := mul_le_mul_of_nonneg_left le (pow_nonneg (by norm_num : (0:ℝ)≤1/2) b)
    unfold FiniteKalaiDistortion.good at h
    let x := (reader p b t).mean success
    let d : ℝ := (1/2)^b
    let u : ℝ := (1/2)^t
    let m := cappedIndexMass (p-1) b*((p-1:ℕ):ℝ)
    change 1-2*d-u ≤ x at ih
    change (1-d)*(1+x) ≤ m*(1+x) at h
    change d*x ≤ d*1 at j
    change 1-2*d-u*(1/2) ≤ m/2*(1+x)
    calc
      _ ≤ ((1-d)*(1+x))/2 := by linarith only [ih,j]
      _ ≤ (m*(1+x))/2 := div_le_div_of_nonneg_right h (by norm_num)
      _ = _ := by ring

end FairTonelliSearch
set_option linter.hashCommand false in
#print axioms FairTonelliSearch.lower
