module

public import BitYPrivateExtract
public import BitYPrivateTreeShape
public import FastEllipticMergedReport

@[expose] public section

/-! A full report is extracted in polynomial work on reached nodes.
The factor count and the widths of every exponent come from verification. -/
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallPart (Tree Factors value extract extractSound verified)
open BitYArithmetic (powCost powStepCost)
open FastEllipticMergedReport (positive)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

private theorem value_length {y : ℕ} {xs : Factors} (ok : verified y xs) : 2^xs.length≤value xs := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    obtain ⟨prime,_,expo⟩ := ok p (List.mem_cons_self ..)
    have rem := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    have step : 2≤p.1^p.2 := (prime.1).trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0<p.1 by have := prime.1; omega) expo)
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul step rem

private theorem factor_dvd {xs : Factors} {p : ℕ × ℕ} (hit : p ∈ xs) : p.1^p.2 ∣ value xs := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.mem_cons] at hit
    rcases hit with rfl | hit
    · exact Nat.dvd_mul_right _ _
    · exact (ih hit).trans (Nat.dvd_mul_left _ _)

theorem extract_size {a : ℕ} (y : ℕ) (t : Tree a) :
    (extract y t).1.length≤a.size ∧ (extract y t).2.size≤a.size ∧
    ∀ p ∈ (extract y t).1, p.2.size≤a.size := by
  obtain ⟨ok,eq⟩ := extractSound y t
  have vp : 0<value (extract y t).1 := (Nat.pow_pos (by decide)).trans_le (value_length ok)
  have r := Nat.le_of_dvd (positive t) (FastEllipticMergedReport.residualDvd y t)
  have total : value (extract y t).1≤a := Nat.le_of_dvd (positive t) ⟨_,eq.symm⟩
  have len := Nat.size_le_size ((value_length ok).trans total)
  rw [Nat.size_pow] at len
  refine ⟨by omega,Nat.size_le_size r,fun p hp => ?_⟩
  have prime := (ok p hp).1.1
  have pCap := (Nat.le_of_dvd vp (factor_dvd hp)).trans total
  have k := Nat.size_le_size ((Nat.pow_le_pow_left prime p.2).trans pCap)
  rw [Nat.size_pow] at k
  exact (size_self _).trans (by omega)

def extractUnit (w : ℕ) : ℕ :=
  w*powStepCost (w+1)+w*(w*(64*w+60)+46)+w*(64*w+60)+82*w+220

theorem extract_price_le {a y w : ℕ} {t : Tree a} (ok : ReachedTree t) (wa : a.size≤w) :
    extractPrice y t≤nodes t*extractUnit w := by
  induction t with
  | one => simp only [nodes,one_mul,extractPrice,extractUnit]; omega
  | prime p h =>
    have width := min_le_left p.size y.size
    simp only [nodes,one_mul,extractPrice,extractUnit]
    omega
  | exhausted a h => simp only [nodes,one_mul,extractPrice,extractUnit]; omega
  | @split a b ha hb l r ihl ihr =>
    obtain ⟨okl,okr⟩ := ok
    have wa₀ := (Nat.size_le_size (Nat.le_mul_of_pos_right a (show 0<b by omega))).trans wa
    have wb₀ := (Nat.size_le_size (Nat.le_mul_of_pos_left b (show 0<a by omega))).trans wa
    have first := ihl okl wa₀
    have second := ihr okr wb₀
    have leftSize := extract_size y l
    have rightSize := extract_size y r
    have cap := Nat.mul_le_mul (leftSize.2.1.trans wa₀)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (rightSize.2.1.trans wb₀)) 60)
    have list := leftSize.1.trans wa₀
    have localCap : 14*(extract y l).1.length+(extract y l).2.size*(64*(extract y r).2.size+60)+125≤extractUnit w := by
      unfold extractUnit
      omega
    rw [nodes,extractPrice,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  | @power a t k ih =>
    obtain ⟨base,exp,child⟩ := ok
    have pos : 0<a := by omega
    have wa₀ : a.size≤w := (Nat.size_le_size (by
      simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1≤k+1 by omega))).trans wa
    have cap := extract_size y t
    have first := ih child wa₀
    have e := (Nat.size_le_size (Nat.pow_le_pow_left base (k+1))).trans wa
    rw [Nat.size_pow] at e
    have expWidth : (k+1).size≤w := (size_self _).trans (by omega)
    have kWidth : k.size≤w := (Nat.size_le_size (Nat.le_succ k)).trans expWidth
    have raiseCap := (factor_width_le a.size (k+1).size (fun p hp => cap.2.2 p hp)).trans
      (Nat.mul_le_mul (cap.1.trans wa₀) (Nat.add_le_add_right
        (Nat.mul_le_mul wa₀ (Nat.add_le_add_right (Nat.mul_le_mul_left 64 expWidth) 60)) 46))
    have residual : (extract y t).2≤a := Nat.le_of_dvd pos (FastEllipticMergedReport.residualDvd y t)
    have outWidth := (Nat.size_le_size (Nat.pow_le_pow_left residual (k+1))).trans wa
    have maxWidth : max 1 ((extract y t).2^(k+1)).size≤w+1 := max_le (by omega) (by omega)
    have powCap : powCost (extract y t).2 (k+1)≤w*powStepCost (w+1)+18 := by
      unfold powCost powStepCost
      exact Nat.add_le_add_right (Nat.mul_le_mul expWidth (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul maxWidth (Nat.add_le_add_right (Nat.mul_le_mul_left 64 maxWidth) 60))) 77)) 18
    have localCap : 30*k.size+factorWidth (k+1).size (extract y t).1+powCost (extract y t).2 (k+1)+100≤extractUnit w := by
      unfold extractUnit
      omega
    rw [nodes,extractPrice,Nat.add_mul,Nat.one_mul]
    omega

theorem extract_reached_counted {a y : ℕ} {t : Tree a} (ok : ReachedTree t) :
    Within extractBody (extractFrame y t) (reportPair y t) (BitCantorPaidTreeBound.potential a*extractUnit a.size) :=
  (extract_counted y t).mono ((extract_price_le ok le_rfl).trans
    (Nat.mul_le_mul_right _ (reached_nodes ok)))

end BitYPrivate
