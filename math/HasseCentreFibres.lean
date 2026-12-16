module

public import HasseOffsetSupport
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Astra 6.2. Every failing integer in a dyadic band forces a
disjoint interval of genuine cyclic offsets into the Parseval exceptional set. -/
noncomputable section
namespace HasseCentreFibres
open Finset CyclicPrimeWindow HasseOffsetEnergy
open scoped Classical BigOperators

def indices (X δ : ℝ) (p : ℕ) : Finset ℕ :=
  Ico ⌈Real.log ((p:ℝ)/X)/δ⌉₊ ⌈Real.log (((p:ℝ)+1/2)/X)/δ⌉₊

theorem memIndices {X δ : ℝ} (xp : 0<X) (dp : 0<δ) {p a : ℕ} (pl : X≤p) :
    a∈indices X δ p ↔ (p:ℝ)≤X*Real.exp (δ*a) ∧ X*Real.exp (δ*a)<(p:ℝ)+1/2 := by
  have pp : 0<(p:ℝ) := xp.trans_le pl
  have p₂ : 0<(p:ℝ)+1/2 := by linarith
  rw [indices,mem_Ico,Nat.ceil_le,Nat.lt_ceil,div_le_iff₀ dp,lt_div_iff₀ dp,
    Real.log_le_iff_le_exp (div_pos pp xp),Real.lt_log_iff_exp_lt (div_pos p₂ xp),
    div_le_iff₀ xp,lt_div_iff₀ xp]
  simp only [mul_comm X,mul_comm δ]

theorem cardinality {X δ : ℝ} (x₁ : 1≤X) (dp : 0<δ) {p : ℕ} (pl : X≤p) (pu : (p:ℝ)≤2*X)
    (mesh : 16*X*δ≤1) : 1/(16*X*δ)≤((indices X δ p).card:ℝ) := by
  have xp : 0<X := by linarith
  have pp : 0<(p:ℝ) := xp.trans_le pl
  have ap : 0≤Real.log ((p:ℝ)/X) := Real.log_nonneg ((one_le_div xp).mpr pl)
  have p₂ : 0<(p:ℝ)+1/2 := by linarith
  have advance := Real.log_le_sub_one_of_pos (div_pos pp p₂)
  rw [Real.log_div pp.ne' p₂.ne'] at advance
  have width : 1/(8*X)≤Real.log (((p:ℝ)+1/2)/X)-Real.log ((p:ℝ)/X) := by
    rw [Real.log_div p₂.ne' xp.ne',Real.log_div pp.ne' xp.ne']
    have slope : 1/(8*X)≤1-(p:ℝ)/((p:ℝ)+1/2) := by
      rw [show 1-(p:ℝ)/((p:ℝ)+1/2)=(1/2)/((p:ℝ)+1/2) by field_simp <;> ring]
      rw [div_le_div_iff₀ (by positivity) p₂];linarith
    linarith only [slope,advance]
  have compare : Real.log ((p:ℝ)/X)≤Real.log (((p:ℝ)+1/2)/X) := by linarith only [width,show (0:ℝ)≤1/(8*X) by positivity]
  have ordered := Nat.ceil_mono (div_le_div_of_nonneg_right compare dp.le)
  rw [indices,Nat.card_Ico,Nat.cast_sub ordered]
  have lower := Nat.ceil_lt_add_one (div_nonneg ap dp.le)
  have upper := Nat.le_ceil (Real.log (((p:ℝ)+1/2)/X)/δ)
  have key : 1/(16*X*δ)≤(Real.log (((p:ℝ)+1/2)/X)-Real.log ((p:ℝ)/X))/δ-1 := by
    have inv : 1≤1/(16*X*δ) := (one_le_div (by positivity)).mpr mesh
    have v := div_le_div_of_nonneg_right width dp.le
    rw [div_div] at v
    have eq : 1/(8*X*δ)=2*(1/(16*X*δ)) := by ring
    linarith only [inv,v,eq]
  rw [sub_div] at key
  linarith only [key,lower,upper]

theorem range {X δ : ℝ} (x₁ : 1≤X) (dp : 0<δ) {p a : ℕ} (pl : X≤p)
    (pu : (p:ℝ)≤2*X) (mem : a∈indices X δ p) : |δ*a|≤1 := by
  have xp : 0<X := by linarith only [x₁]
  have h := (memIndices xp dp pl).mp mem
  have bound : Real.exp (δ*a)<Real.exp 1 := by
    apply lt_of_lt_of_le ((lt_div_iff₀ xp).mpr (by rw [mul_comm];exact h.2))
    apply (div_le_iff₀ xp).mpr
    have e : (5:ℝ)/2≤Real.exp 1 := Real.exp_one_gt_d9.le.trans' (by norm_num)
    linarith only [pu,x₁,mul_le_mul_of_nonneg_right e xp.le]
  rw [abs_of_nonneg (mul_nonneg dp.le (Nat.cast_nonneg _))]
  exact (Real.exp_lt_exp.mp bound).le

theorem count {X δ t B : ℝ} {M : ℕ+} (x₁ : 1≤X) (dp : 0<δ) (period : 1<(M:ℕ)*δ)
    (mesh : 16*X*δ≤1) {A : Finset (G M)} (ap : A.Nonempty) (J : Finset (G M))
    (P : G M→ℂ) (k : ℕ) (tz : 0≤t) (bound : ∀j∈J,‖P j‖^k≤B)
    (fail : Finset ℕ) (band : ∀p∈fail,X≤(p:ℝ) ∧ (p:ℝ)≤2*X)
    (forced : ∀p∈fail,∀a∈indices X δ p,t<‖series J (middle A P k) (a:G M)‖) :
    ((fail.card:ℝ)/(16*X*δ))*t^2≤((M:ℕ):ℝ)*(coefficient A 0*B^2) := by
  have xp : 0<X := by linarith only [x₁]
  let U := fail.biUnion (indices X δ)
  let bad := univ.filter (fun a : G M => t<‖series J (middle A P k) a‖)
  have dj : ∀p∈fail,∀q∈fail,p≠q → Disjoint (indices X δ p) (indices X δ q) := by
    intro p hp q hq ne;apply disjoint_left.mpr;intro a ha hb
    obtain ⟨p₁,p₂⟩ := (memIndices xp dp (band p hp).1).mp ha
    obtain ⟨q₁,q₂⟩ := (memIndices xp dp (band q hq).1).mp hb
    rcases lt_or_gt_of_ne ne with h|h
    · have r : (p:ℝ)+1≤q := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [r,p₂,q₁]
    · have r : (q:ℝ)+1≤p := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [r,q₂,p₁]
  have finite : ∀a∈U,a<(M:ℕ) := by
    intro a ha
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp ha
    have small := (le_abs_self (δ*a)).trans (range x₁ dp (band p hp).1 (band p hp).2 h)
    have r : (a:ℝ)<(M:ℕ) := (mul_lt_mul_iff_left₀ dp).mp (by rw [mul_comm (a:ℝ)];exact small.trans_lt period)
    exact_mod_cast r
  have fit := card_le_card_of_injOn (s:=U) (t:=bad) (fun a : ℕ => (a:G M)) (by
    intro a ha;obtain ⟨p,hp,h⟩ := mem_biUnion.mp ha
    exact mem_filter.mpr ⟨mem_univ _,forced p hp a h⟩) (by
    intro a ha b hb eq
    simpa only [ZMod.val_natCast_of_lt (finite a ha),ZMod.val_natCast_of_lt (finite b hb)] using congrArg ZMod.val eq)
  have hcard : (fail.card:ℝ)/(16*X*δ)≤(U.card:ℝ) := by
    rw [show U.card=∑p∈fail,(indices X δ p).card from card_biUnion dj,Nat.cast_sum]
    have f := sum_le_sum (s:=fail) (fun p hp => cardinality x₁ dp (band p hp).1 (band p hp).2 mesh)
    simpa only [sum_const,nsmul_eq_mul,mul_one_div] using f
  exact (mul_le_mul_of_nonneg_right (hcard.trans (Nat.cast_le.mpr fit)) (sq_nonneg _)).trans (exceptional ap J P k tz bound)
end HasseCentreFibres
#print axioms HasseCentreFibres.count
