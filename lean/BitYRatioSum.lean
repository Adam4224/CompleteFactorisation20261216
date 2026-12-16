module

public import BitYRatioProduct

@[expose] public section

/-! Sum a finite family by an exact common denominator. No gcd or
iteration whose trip count is the denominator value is needed. -/
namespace BitYRatio
open BitXCode BitYFeasible BitYMetadata BitYCost Finset
set_option maxRecDepth 19000
set_option maxHeartbeats 3500000

variable {S : Type} {e : S → T} {w n : S → ℕ} {x : S → ℚ}

theorem R.sum {f : S → ℕ → ℚ} (len : Num e w n) (dim : Small w n)
    (entries : R (elemInput e n) (fun u => w u.1) (fun u => f u.1 u.2.val)) :
    R e w (fun s => ∑ i ∈ range (n s), f s i) := by
  obtain ⟨a,d,ha,hd,hp,he⟩ := entries
  have D := product len dim hd
  let b : ∀ s, Fin (n s) → ℤ := fun s i => a ⟨s,i⟩ * (↑(denom d s / d ⟨s,i⟩) : ℤ)
  have up := D.bind (fun u : Index n => u.1) (elemBase e n w)
  have v := Vec.ofFn (F:=b) len dim (ha.mul (BitYMetadata.cast (up.div hd)))
  refine ⟨_,_,v.sum,D,denom_pos hp,fun s => ?_⟩
  dsimp only
  rw [← Fin.sum_univ_eq_sum_range (f s),List.sum_ofFn,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have z : f s i.val = (a ⟨s,i⟩:ℚ) / (d ⟨s,i⟩:ℚ) := he ⟨s,i⟩
  have i1 : (d ⟨s,i⟩:ℚ) ≠ 0 := by exact_mod_cast (hp ⟨s,i⟩).ne'
  have i2 : (denom d s:ℚ) ≠ 0 := by exact_mod_cast (denom_pos hp s).ne'
  dsimp only [b]
  rw [z,Int.cast_mul,Int.cast_natCast,Nat.cast_div (divides d s i) i1]
  field_simp

theorem clipped (a : ℤ) (d : ℕ) :
    max (0:ℚ) ((a:ℚ) / d) = (a.toNat:ℚ) / d := by
  rcases le_total 0 a with h | h
  · rw [max_eq_right (div_nonneg (by exact_mod_cast h) (by positivity))]
    exact congrArg (fun q : ℚ => q / d) (by exact_mod_cast (Int.toNat_of_nonneg h).symm)
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)),
      Int.toNat_of_nonpos h,Nat.cast_zero,zero_div]

theorem R.clip (r : R e w x) : R e w (fun s => max 0 (x s)) := by
  obtain ⟨a,b,ha,hb,hp,he⟩ := r
  refine ⟨_,_,BitYMetadata.cast (positive ha),hb,hp,fun s => ?_⟩
  dsimp only
  rw [he,clipped,Int.cast_natCast]

theorem R.floor (r : R e w x) : Num e w (fun s => ⌊x s⌋₊) := by
  obtain ⟨a,b,ha,hb,hp,he⟩ := r
  apply ((positive ha).div hb).eq
  intro s
  have q : ⌊max 0 (x s)⌋₊ = ⌊x s⌋₊ := by
    rcases le_total 0 (x s) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h,Nat.floor_zero,Nat.floor_of_nonpos h]
  rw [← q,he,clipped,Nat.floor_div_eq_div]

end BitYRatio
#print axioms BitYRatio.R.sum
#print axioms BitYRatio.R.floor
