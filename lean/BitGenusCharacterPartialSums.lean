module

public import CharacterAbel

@[expose] public section

/-! Astra 6.2. The nonprincipal staircase is bounded by both the prefix and the
complementary suffix of its last period. -/
noncomputable section
namespace BitGenusCharacterPartialSums

open Finset CharacterPhases AbelStairs
open scoped BigOperators

theorem bound {q : ℕ} (hq : 0<q) (χ : Character q) (non : χ≠1)
    {x : ℝ} (hx : 1≤x) :
    ‖stairs ((χ ·) : ℕ→ℂ) x‖ ≤ min x ((q:ℝ)/2) := by
  let f := fun n : ℕ => χ ((n+1:ℕ):ZMod q)
  let n := ⌊x⌋₊
  let r := n%q
  have normPartial (a k : ℕ) : ‖∑j∈range k,f (a+j)‖≤(k:ℝ) := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun j _ => χ.norm_le_one _)).trans
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,le_refl]
  have prefixBound (k : ℕ) : ‖∑j∈range k,f j‖≤(k:ℝ) := by
    simpa only [zero_add] using normPartial 0 k
  have block (k : ℕ) : ∀v : ℕ,(∑j∈range (q*k+v),f j)=∑j∈range v,f j := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro v
      rw [Nat.mul_succ,Nat.add_assoc,ih,sum_range_add,
        show ∑j∈range q,f j=0 from CharacterAbel.period hq χ non,zero_add]
      apply sum_congr rfl
      intro j _
      simp [f,Nat.cast_add,ZMod.natCast_self]
  have mod_eq : (∑j∈range n,f j)=∑j∈range r,f j := by
    conv_lhs => rw [←Nat.div_add_mod n q,block]
  have hr : r≤q := (Nat.mod_lt n hq).le
  have whole : (∑j∈range r,f j)+(∑j∈range (q-r),f (r+j))=0 := by
    rw [←sum_range_add,Nat.add_sub_of_le hr]
    exact CharacterAbel.period hq χ non
  have negSuffix : (∑j∈range r,f j)=-(∑j∈range (q-r),f (r+j)) := by
    calc
      _ = ((∑j∈range r,f j)+(∑j∈range (q-r),f (r+j)))-
          (∑j∈range (q-r),f (r+j)) := by abel
      _ = _ := by rw [whole,zero_sub]
  change ‖∑j∈range n,f j‖≤min x ((q:ℝ)/2)
  apply le_min
  · exact (prefixBound n).trans (Nat.floor_le (zero_le_one.trans hx))
  · rw [mod_eq]
    have right : ‖∑j∈range r,f j‖≤(q:ℝ)-(r:ℝ) := by
      rw [negSuffix,norm_neg,←Nat.cast_sub hr]
      exact normPartial r (q-r)
    linarith only [prefixBound r,right]

end BitGenusCharacterPartialSums

set_option linter.hashCommand false in
#print axioms BitGenusCharacterPartialSums.bound
