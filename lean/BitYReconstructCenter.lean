module

public import BitYReconstructOrder
public import BitPublicLiftBounds

@[expose] public section

/-! Centering a signed coefficient by one modulus. The division at two,
addition, remainder and subtraction fit the same quadratic source debit. -/
namespace BitYReconstruct
open BitXCode BitYCost
open BitPublicOrderClock (width)
open BitPublicLiftClock (divideTicks)
open BitYArithmetic (intDivCost)

set_option maxRecDepth 18000

theorem width_add (a b : ℤ) : width (a+b)≤max (width a) (width b)+1 := by
  have h := (Nat.size_le_size (Int.natAbs_add_le a b)).trans (BitPublicLiftBounds.size_add _ _)
  unfold width
  cases le_total a.natAbs.size b.natAbs.size with
  | inl le =>
    rw [max_eq_right le] at h
    rw [max_eq_right (Nat.add_le_add_right le 1)]
    omega
  | inr le =>
    rw [max_eq_left le] at h
    rw [max_eq_left (Nat.add_le_add_right le 1)]
    omega

theorem half_width (q : ℤ) : width (q/2)≤width q+1 := by
  have lo := neg_abs_le q
  have hi := le_abs_self q
  have near : |q/2|≤|q|+1 := abs_le.mpr ⟨by omega, by omega⟩
  have cast : ((q/2).natAbs:ℤ)≤((q.natAbs+1:ℕ):ℤ) := by
    simpa only [Int.natCast_natAbs,Nat.cast_add,Nat.cast_one] using near
  have hs := (Nat.size_le_size (show (q/2).natAbs≤q.natAbs+1 by exact_mod_cast cast)).trans
    (BitPublicLiftBounds.size_add q.natAbs 1)
  have one : (1:ℕ).size = 1 := by decide
  rw [one] at hs
  unfold width
  by_cases small : q.natAbs.size = 0
  · have zero : q = 0 := Int.natAbs_eq_zero.mp (Nat.size_eq_zero.mp small)
    subst q
    decide
  · rw [max_eq_left (by omega)] at hs
    omega

theorem mod_width (q x : ℤ) : width (x%q)≤max (width x) (width q) := by
  by_cases hz : q=0
  · simp [hz]
  have h := Int.emod_nonneg x hz
  have t : x%q < (q.natAbs:ℤ) := by
    by_cases pos : 0<q
    · simpa only [Int.natCast_natAbs, abs_of_pos pos] using Int.emod_lt_of_pos x pos
    · have ng : 0 < -q := by omega
      have v := Int.emod_lt_of_pos x ng
      simpa only [Int.emod_neg,Int.natCast_natAbs,abs_of_neg (show q<0 by omega)] using v
  have n : (x%q).natAbs≤q.natAbs := by
    have cast : ((x%q).natAbs:ℤ)≤(q.natAbs:ℤ) := by
      rw [Int.natCast_natAbs,abs_of_nonneg h]
      exact t.le
    exact_mod_cast cast
  exact (Nat.add_le_add_right (Nat.size_le_size n) 1).trans (le_max_right _ _)

def centerAfterHalf : T :=
  let q := T.snd (.fst .outer)
  let x := T.fst (.fst .outer)
  let half := T.arg
  subInt (modInt (addInt x half) q) half

def centerHead (Q X : T) : T :=
  .app (.lam (.app (.lam centerAfterHalf) (divInt (.snd .arg) (signed 2)))) (.mk X Q)

theorem center_head {A : ℕ} {Q X ρ : T} {q x : ℤ} {i j : ℕ}
    (hq : Within Q ρ (integer q) i) (hx : Within X ρ (integer x) j) :
    Within (centerHead Q X) ρ (integer (HenselCertificate.center q x))
      (i+j+250*divideTicks A x q) := by
  let half := q/2
  let env := push (.pair (integer x) (integer q))
    (.app (.lam centerAfterHalf) (divInt (.snd .arg) (signed 2))) ρ
  let inner := push (integer half) centerAfterHalf env
  have q' : Within (.snd .arg) env (integer q) 3 := Within.arg.right
  have dv := div_int q' (Within.literal (y:=integer 2))
  have hq' : Within (.snd (.fst .outer)) inner (integer q) 5 := Within.outer.left.right
  have hx' : Within (.fst (.fst .outer)) inner (integer x) 5 := Within.outer.left.left
  have hv : Within .arg inner (integer half) 2 := Within.arg
  have add := add_int hx' hv
  have rem := mod_int add hq'
  have out := sub_int rem hv
  have body := Within.app Within.lam dv out
  refine (Within.app Within.lam (Within.mk hx hq) body).mono ?_
  let s := width x+width q+1
  have sw : 0<s := by dsimp [s]; omega
  have wq : q.natAbs.size+2≤s := by unfold s width; omega
  have wh : half.natAbs.size≤s := by
    have h := half_width q
    change width half ≤ _ at h
    unfold width at h
    unfold s width
    omega
  have wx : x.natAbs.size≤s := by unfold s width; omega
  have wa : (x+half).natAbs.size≤s+1 := by
    have hw := width_add x half
    have m : max (width x) (width half)≤s+1 := max_le (by unfold s; omega) (by unfold width; omega)
    have u := hw.trans (Nat.add_le_add_right m 1)
    unfold width at u
    omega
  have wr : ((x+half)%q).natAbs.size≤s+1 := by
    have h := mod_width q (x+half)
    unfold width at h
    have u : ((x+half)%q).natAbs.size+1≤s+1+1 := h.trans (max_le (by omega) (by omega))
    omega
  have halfCost : intDivCost q.natAbs.size (2:ℤ).natAbs.size ≤ intDivCost s s := by
    unfold intDivCost
    have two : (2:ℤ).natAbs.size = 2 := by decide
    rw [two]
    gcongr <;> omega
  have remCost : intDivCost (x+half).natAbs.size q.natAbs.size ≤ intDivCost (s+1) (s+1) := by
    unfold intDivCost
    gcongr <;> omega
  have bill : 16*s^2≤divideTicks A x q := by
    change _≤16*(A+1)*s^2
    gcongr
    omega
  have room : intDivCost s s+intDivCost (s+1) (s+1)+600*s+650≤250*(16*s^2) := by
    unfold intDivCost
    nlinarith
  have paid := room.trans (Nat.mul_le_mul_left 250 bill)
  omega

end BitYReconstruct
