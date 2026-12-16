module

public import BitYBirdLoop

@[expose] public section

/-!
A counted implementation of the same integer determinant as the probe
cursor. The input closure may be evaluated repeatedly. Each intermediate
square is materialized once and subsequent lookups use its two trie keys.
The final sign depends on the parity of the dimension.
-/
namespace BitYBird
open BitXCode BitXHeap.Tree BitXDet BitYCost

def finish : T :=
  let top := get (get .arg (.literal .nil)) (.literal .nil)
  .branch (.fst (.fst (index 1))) (.app intNegCode top) top

def run : T :=
  let initial := T.app (.lam saveBody) .arg
  let count := T.app predCode (.fst .arg)
  .app (.lam finish) (.app (.lam loop) (.mk count initial))

def body : T := .branch (index 1) (.literal (integer 1))
  (.app (.lam run) (.mk (index 1) .arg))

def code : T := .lam (.lam body)

def price (n W K : ℕ) :=
  tablePrice n K + n*stagePrice n W K + 59*n + 15*width n W + 122

variable {n W K : ℕ} {A : Square n} {f x ρ : T}

theorem finish_counted {m : ℕ} {M : Square (m+1)} {t : T}
    (h : Packed M t) (hw : Width M W) (z : T) :
    Within finish (.pair t (.pair finish (.pair (.pair (num (m+1)) f) z)))
      (integer ((-1:ℤ)^m * M 0 0)) (44*(m+1)+15*W+79) := by
  let env := T.pair t (.pair finish (.pair (.pair (num (m+1)) f) z))
  have parity := BitYArithmetic.left
    (BitYTrie.frame_counted 1 (.pair (num (m+1)) f) (ρ:=env) rfl)
  have v : Within (.literal .nil) env (num ((0 : Fin (m+1)).val)) 1 := .literal
  have top := h.read (i:=0) (j:=0) Within.arg v v
  by_cases even : Even m
  · rw [even.neg_one_pow,one_mul]
    have odd : (m+1)%2=1 := by rw [Nat.even_iff] at even; omega
    exact (Within.yes (exact_cost (BitYArithmetic.odd parity odd)) top).mono (by omega)
  · have odd := Nat.not_even_iff_odd.mp even
    rw [odd.neg_one_pow,neg_one_mul]
    have low : (m+1)%2≠1 := by rw [Nat.even_iff] at even; omega
    obtain ⟨c,hc,ec⟩ := top
    obtain ⟨d,hd,ed⟩ := BitYArithmetic.intNeg_counted ec
    have := hw 0 0
    exact ⟨_,by omega,.no (BitYArithmetic.even parity low) ed⟩

theorem body_counted (h : Reader A f K) (hw : Width A W) (z : T) :
    Within body (.pair f (.pair body (.pair (num n) z))) (integer (BitYDet.eval n A))
      (tablePrice n K+n*stagePrice n W K+59*n+15*width n W+118) := by
  have dim := BitYTrie.frame_counted 1 (num n) (ρ := .pair f (.pair body (.pair (num n) z))) rfl
  cases n with
  | zero => exact ⟨_,by omega,.no (BitYArithmetic.zero dim) .literal⟩
  | succ m =>
    let env := T.pair f (.pair body (.pair (num (m+1)) z))
    let entry := T.pair (.pair (num (m+1)) f) (.pair run env)
    obtain ⟨s,es,hs⟩ := save_counted h (.pair saveBody entry)
    have init : Packed (stage A 0) s := by rwa [stage_zero]
    obtain ⟨t,et,ht⟩ := loop_counted h hw (.pair run env) 0 m (by omega) init
    rw [Nat.zero_add] at ht
    have cnt : Counted (.fst .arg) entry (num (m+1)) 3 := .fst (.fst .env)
    obtain ⟨d,hd,ed⟩ := BitYArithmetic.pred_counted cnt
    rw [Nat.add_sub_cancel] at ed
    have endRun := finish_counted (f := f) ht (stage_width hw m (by omega)) (.pair run env)
    have size : (m+1).size ≤ m+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have bound := Nat.mul_le_mul_right (stagePrice (m+1) W K) (show m ≤ m+1 by omega)
    rw [BitYDet.eval,BitYDet.rows_eq]
    refine (Within.positive (exact_cost dim) (Nat.succ_pos m)
      (Within.app .lam ((exact_cost dim).mk .arg) (Within.app .lam
        (Within.app .lam ((exact_cost ed).mk (Within.app .lam .arg es)) et) endRun))).mono ?_
    omega

theorem counted {a b : T} {p q : ℕ} (len : Within a ρ (num n) p)
    (matrix : Within b ρ f q) (h : Reader A f K) (hw : Width A W) :
    Within (.app (.app code a) b) ρ (integer (BitIntegerProbeCursor.determinant n A))
      (p+q+price n W K) := by
  rw [BitYDet.replaces]
  unfold price
  exact (Within.app (Within.app .lam len .lam) matrix
    (body_counted h hw (.pair (.lam body) ρ))).mono (by omega)

theorem determinant (ρ : T) :
    Realizes (Arrow RN (fun d => Arrow
      (Arrow (RF d) (fun _ => Arrow (RF d) (fun _ => RI))) (fun _ => RI)))
      BitIntegerProbeCursor.determinant code ρ := by
  rw [BitYDet.replaces]
  apply Realizes.lam
  rintro d _ rfl
  apply Realizes.lam
  intro A f hf
  obtain ⟨K,h⟩ := reader_exists (A:=A) hf
  obtain ⟨W,hw⟩ := width_exists A
  exact ⟨_,(body_counted h hw _).value,rfl⟩

theorem price_mono {a b c : ℕ} (ha : n ≤ a) (hb : W ≤ b) (hc : K ≤ c) :
    price n W K ≤ price a b c := by
  unfold price stagePrice tablePrice rowPrice stepPrice totalPrice sumStep termPrice
    width BitYArithmetic.intMulCost
  gcongr

theorem price_bound (n W K : ℕ) :
    price n W K ≤ 10000000 * (n+W+K+1)^8 := by
  let s := n+W+K
  have h : price n W K ≤ price s s s := price_mono (by unfold s; omega)
    (by unfold s; omega) (by unfold s; omega)
  refine h.trans ?_
  change price s s s ≤ 10000000 * (s+1)^8
  unfold price stagePrice tablePrice rowPrice stepPrice totalPrice sumStep termPrice
    width BitYArithmetic.intMulCost
  apply Int.ofNat_le.mp
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

end BitYBird

set_option linter.hashCommand false in
#print axioms BitYBird.determinant
set_option linter.hashCommand false in
#print axioms BitYBird.counted
set_option linter.hashCommand false in
#print axioms BitYBird.price_bound
