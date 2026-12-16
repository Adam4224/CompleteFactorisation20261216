module

public import BitYRetainGaussBits

@[expose] public section

/-! Each actual reduction yields short coordinates and short representatives.
No domain condition or transport through an ideal class is needed. -/
namespace BitYRetainGauss
open EllipticGaussReduction EllipticReducedKronecker
open PrivateBoundedGauss
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
variable {q : Form} {B : Basis} {m : ℤ}


open PrivateProductHNF PrivateIdealBasis
open ConcretePrivateMultiplier (index norm dot)
open KalaiClassLaw (Reduced)
variable {N : ℕ} {d : ℤ}



theorem sq_abs (x : ℤ) : |x| ≤ x*x := by
  rcases le_or_gt x 0 with h|h
  · rw [abs_of_nonpos h]
    rcases h.eq_or_lt with e|l
    · simp [e]
    have a := mul_le_mul_of_nonpos_left (show x≤-1 by omega) h
    simpa using a
  · rw [abs_of_pos h]
    exact le_mul_of_one_le_right h.le h

theorem coord_bound (hd : d<0) (z : Zsqrtd d) :
    |z.re|≤ConcretePrivateMultiplier.norm z ∧ |z.im|≤ConcretePrivateMultiplier.norm z := by
  have a := sq_abs z.re
  have b := sq_abs z.im
  have c := mul_le_mul_of_nonneg_right (show d≤-1 by omega) (mul_self_nonneg z.im)
  unfold ConcretePrivateMultiplier.norm
  rw [mul_assoc d]
  constructor <;> linarith only [a,b,c,abs_nonneg z.re,abs_nonneg z.im]

theorem both_coords (hd : d<0) (z : Zsqrtd d)
    (h : (ConcretePrivateMultiplier.norm z).natAbs.size≤width N) :
    z.re.natAbs.size≤width N ∧ z.im.natAbs.size≤width N := by
  obtain ⟨p,r⟩ := coord_bound hd z
  rw [← Int.natCast_natAbs] at p r
  exact ⟨(Nat.size_le_size (by omega)).trans h,(Nat.size_le_size (by omega)).trans h⟩

open PrivateCanonicalProduct

theorem endpoint (I T : Reduced N) :
    let o := PairCode.reduce (KalaiClassLaw.disc N) (.ofAccepted I) (.ofAccepted T)
    let z := o.2.1
    let w := o.2.2
    o.1.a.size≤width N ∧ o.1.r.natAbs.size≤width N ∧
      z.re.natAbs.size≤width N ∧ z.im.natAbs.size≤width N ∧
      w.re.natAbs.size≤width N ∧ w.im.natAbs.size≤width N ∧
      (index z w).natAbs.size≤width N := by
  intro o z w
  let q := form I T
  let B := reduce q
  have u := (run_budget I T).2.2
  have eq : changeForm q B = rawForm z w := raw_change _ _ _
  have a : first q B = ConcretePrivateMultiplier.norm z := congrArg Prod.fst eq
  have b : mixed q B = 2*dot z w := congrArg (fun v : Form => v.2.1) eq
  have c : second q B = ConcretePrivateMultiplier.norm w := congrArg (fun v : Form => v.2.2) eq
  have za : (ConcretePrivateMultiplier.norm z).natAbs.size≤width N := a ▸ (show (first q B).natAbs.size≤width N from u.first)
  have wa : (ConcretePrivateMultiplier.norm w).natAbs.size≤width N := c ▸ (show (second q B).natAbs.size≤width N from u.second)
  have da : (2*dot z w).natAbs.size≤width N := b ▸ (show (mixed q B).natAbs.size≤width N from u.mixed)
  obtain ⟨zr,zi⟩ := both_coords (disc_negative I) z za
  obtain ⟨wr,wi⟩ := both_coords (disc_negative I) w wa
  refine ⟨?_,?_,zr,zi,wr,wi,?_⟩
  · change (ConcretePrivateMultiplier.norm z/index z w).toNat.size≤_
    apply le_trans _ za
    apply Nat.size_le_size
    exact le_trans (by omega : _ ≤ (ConcretePrivateMultiplier.norm z/index z w).natAbs)
      (Int.natAbs_ediv_le_natAbs _ _)
  · change (dot z w/index z w).natAbs.size≤_
    exact (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans
      ((Nat.size_le_size (by omega)).trans da)
  · have e : index z w = (I.a:ℤ)*(T.a:ℤ)^2 := (entry_data (disc_negative I) I T).2.1
    rw [e]
    apply le_trans _ (budget_bits N)
    apply Nat.size_le_size
    have p : 0≤(I.a:ℤ)*(T.a:ℤ)^2 := by positivity
    have h := det_le I T
    have l : limit N≤2*spanBudget N := by
      unfold spanBudget
      nlinarith [show 0≤3*N*(limit N)^2 by omega]
    omega

end BitYRetainGauss
#print axioms BitYRetainGauss.endpoint
