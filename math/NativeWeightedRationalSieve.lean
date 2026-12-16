module

public import NativeWeightedRationalEnergy

@[expose] public section

/-! Astra 6.2. Actual prime-modulus Fourier bound, including the marked
coordinate and the denominator-weighted coefficients on integer products. -/
noncomputable section
namespace NativeWeightedRationalSieve

open Finset RationalProjection ResidueEnergy OriginalRational NativeWeightedRationalEnergy
open scoped Classical BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 15500

private theorem testBucket {X J : Type*} [DecidableEq J] (s : Finset X) (keys : Finset J)
    (key : X→J) (w : X→ℝ) (inSet : ∀x∈s,key x∈keys) (f : J→ℝ) :
    (∑j∈keys,bucket s key w j*f j)=∑x∈s,w x*f (key x) := by
  simp only [bucket,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x hx=>by simp [inSet x hx]

def energy (q : ℕ) [NeZero q] (vs bs : Finset ℕ) (w : ℕ→ℝ) (Q : ℕ) : ℝ :=
  if h : Q=0 then 0 else
    letI : NeZero Q := ⟨h⟩
    NativeWeightedRationalEnergy.markedEnergy (vs ×ˢ bs)
      (fun z=>coords Q q z.1/coords Q q z.2) (fun z=>w z.2)

def marked (q : ℕ) (vs bs : Finset ℕ) (w : ℕ→ℝ) (s : (ZMod q)ˣ) (j : ℕ) : ℝ :=
  if (j:ZMod q)=(s:ZMod q) then weightedMultiplicity vs bs w j else 0

theorem productHistogram (Q q : ℕ) (vs bs s : Finset ℕ) (w : ℕ→ℝ)
    (range : ∀ v ∈ vs, ∀ b ∈ bs, v*b ∈ s)
    (vc : ∀ v ∈ vs, v.Coprime Q ∧ v.Coprime q)
    (bc : ∀ b ∈ bs, b.Coprime Q ∧ b.Coprime q) (u : (ZMod Q)ˣ) (h : (ZMod q)ˣ) :
    bucket (vs ×ˢ bs) (fun z => coords Q q z.1 * coords Q q z.2) (fun z=>w z.2) (u,h) =
      countAt Q s (marked q vs bs w h) (u:ZMod Q) := by
  classical
  let test (j : ℕ) : ℝ := if (j:ZMod Q)=(u:ZMod Q) ∧ (j:ZMod q)=(h:ZMod q) then 1 else 0
  have all (z : ℕ × ℕ) (hz : z ∈ vs ×ˢ bs) := range z.1 (mem_product.mp hz).1 z.2 (mem_product.mp hz).2
  have transfer := testBucket (vs ×ˢ bs) s (fun z : ℕ × ℕ => z.1*z.2) (fun z=>w z.2) all test
  calc
    _ = ∑ z ∈ vs ×ˢ bs, w z.2*test (z.1*z.2) := by
      unfold bucket
      apply sum_congr rfl
      intro z hz
      obtain ⟨vQ,vq⟩ := vc z.1 (mem_product.mp hz).1
      obtain ⟨bQ,bq⟩ := bc z.2 (mem_product.mp hz).2
      have same : coords Q q z.1 * coords Q q z.2 = (u,h) ↔
          (((z.1*z.2:ℕ):ZMod Q) = (u:ZMod Q) ∧ ((z.1*z.2:ℕ):ZMod q) = (h:ZMod q)) := by
        simp only [coords,Prod.mk_mul_mk,Prod.mk.injEq,Units.ext_iff,
          Units.val_mul,unitVal vQ,unitVal vq,unitVal bQ,unitVal bq,Nat.cast_mul]
      by_cases e : coords Q q z.1 * coords Q q z.2=(u,h)
      · simp [test,e,same.mp e]
      · simp only [if_neg e,test,if_neg (mt same.mpr e),mul_zero]
    _ = ∑ j ∈ s, weightedMultiplicity vs bs w j*test j := transfer.symm
    _ = _ := by
      apply sum_congr rfl; intro j _
      by_cases eQ : (j:ZMod Q)=(u:ZMod Q) <;> by_cases eq : (j:ZMod q)=(h:ZMod q) <;>
        simp [marked,test,eQ,eq]

theorem oneModulus (Q q : ℕ) [NeZero Q] [NeZero q] (vs bs s : Finset ℕ) (w : ℕ→ℝ)
    (range : ∀ v ∈ vs, ∀ b ∈ bs, v*b ∈ s)
    (vc : ∀ v ∈ vs, v.Coprime Q ∧ v.Coprime q)
    (bc : ∀ b ∈ bs, b.Coprime Q ∧ b.Coprime q) :
    (Q:ℝ) * energy q vs bs w Q ≤
    ∑ h : (ZMod q)ˣ, ∑ k ∈ Ico 1 Q,
      ‖AdditiveSieve.poly s (fun j => ((marked q vs bs w h j):ℂ)) ((k:ℝ)/Q)‖^2 := by
  rw [energy,dif_neg (NeZero.ne Q),NativeWeightedRationalEnergy.markedRatioToProduct,
    NativeWeightedRationalEnergy.markedEnergy,mul_sum]
  apply sum_le_sum
  intro h _
  rw [← NativeWeightedRationalEnergy.marginal]
  have lookup := fun u => productHistogram Q q vs bs s w range vc bc u h
  simp_rw [lookup]
  let a := marked q vs bs w h
  let c := (∑ j ∈ s,a j)/(Q:ℝ)
  have min := meanMinimizes (fun u : (ZMod Q)ˣ => countAt Q s a (u:ZMod Q)) c
  have lift := overUnits (fun u : ZMod Q => (countAt Q s a u-c)^2) (fun _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (min.trans lift) (Nat.cast_nonneg Q)).trans_eq (nonzeroFrequencies Q s a)

theorem coefficientEnergy (q : ℕ) [NeZero q] (vs bs s : Finset ℕ) (w : ℕ→ℝ) :
    (∑ h : (ZMod q)ˣ, ∑ j ∈ s, ‖((marked q vs bs w h j):ℂ)‖^2) ≤
      ∑ j ∈ s, (weightedMultiplicity vs bs w j)^2 := by
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  let part (u : ZMod q) : ℝ := if (j:ZMod q)=u then (weightedMultiplicity vs bs w j)^2 else 0
  calc
    _ = ∑ h : (ZMod q)ˣ, part h := by
      apply sum_congr rfl; intro h _
      by_cases e : (j:ZMod q)=(h:ZMod q) <;> simp [marked,part,e,Complex.norm_real,Real.norm_eq_abs,_root_.sq_abs]
    _ ≤ ∑ u : ZMod q, part u := overUnits part (fun u => by dsimp only [part]; split <;> positivity)
    _ = _ := by simp [part]

theorem nonnegative (q : ℕ) [NeZero q] (vs bs : Finset ℕ) (w : ℕ→ℝ) (Q : ℕ) : 0≤energy q vs bs w Q := by
  unfold energy
  split
  · exact le_rfl
  · next hn =>
      letI : NeZero Q := ⟨hn⟩
      apply sum_nonneg; intro _ _; apply sum_nonneg; intro _ _; exact sq_nonneg _

/-- Exact full-law error estimate. Both the marked residue and the
sampling prime vary. Each `energy` integrates every unit ratio at that prime. -/
theorem beforeDeletion (q : ℕ) [NeZero q] (M lo : ℕ) (mpos : 0<M) (moduli vs bs s : Finset ℕ) (w : ℕ→ℝ)
    (primes : ∀ Q ∈ moduli, Q.Prime) (inBand : ∀ Q ∈ moduli, lo≤Q ∧ Q≤M)
    (range : ∀ v ∈ vs, ∀ b ∈ bs, v*b ∈ s) (T : ℕ) (bound : ∀ j ∈ s, j≤T)
    (vc : ∀ Q ∈ moduli, ∀ v ∈ vs, v.Coprime Q ∧ v.Coprime q)
    (bc : ∀ Q ∈ moduli, ∀ b ∈ bs, b.Coprime Q ∧ b.Coprime q) :
    (lo:ℝ) * (∑ Q ∈ moduli, energy q vs bs w Q) ≤
      ((M:ℝ)^2+4*Real.pi*(T+1)) * ∑ j ∈ s, (weightedMultiplicity vs bs w j)^2 := by
  let E (h : (ZMod q)ˣ) (Q : ℕ) :=
    ∑ k ∈ Ico 1 Q, ‖AdditiveSieve.poly s (fun j => (marked q vs bs w h j:ℂ)) ((k:ℝ)/Q)‖^2
  let C : ℝ := (M:ℝ)^2+4*Real.pi*(T+1)
  calc
    _ = ∑ Q ∈ moduli, (lo:ℝ)*energy q vs bs w Q := mul_sum _ _ _
    _ ≤ ∑ Q ∈ moduli, ∑ h : (ZMod q)ˣ, E h Q := by
      apply sum_le_sum; intro Q hQ
      letI : NeZero Q := ⟨(primes Q hQ).ne_zero⟩
      have le : (lo:ℝ) ≤ Q := by exact_mod_cast (inBand Q hQ).1
      exact (mul_le_mul_of_nonneg_right le (nonnegative _ _ _ _ _)).trans
        (oneModulus Q q vs bs s w range (vc Q hQ) (bc Q hQ))
    _ = ∑ h : (ZMod q)ˣ, ∑ Q ∈ moduli, E h Q := sum_comm
    _ ≤ ∑ h : (ZMod q)ˣ, C * (∑ j ∈ s, ‖(marked q vs bs w h j : ℂ)‖^2) := by
      apply sum_le_sum; intro h _
      exact PrimeSieve.primeLargeSieve M mpos moduli primes (fun Q hQ => (inBand Q hQ).2) s _ T bound
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (coefficientEnergy q vs bs s w) (by dsimp only [C]; positivity)



theorem originalEnergy (q : ℕ) [NeZero q] (M lo : ℕ) (mpos : 0<M)
    (moduli vs bs : Finset ℕ) (w : ℕ→ℝ)
    (primes : ∀Q∈moduli,Q.Prime) (inBand : ∀Q∈moduli,lo≤Q ∧ Q≤M)
    (T : ℕ) (size : ∀v∈vs,∀b∈bs,v*b≤T) (vpos : ∀v∈vs,0<v)
    (denPrime : ∀b∈bs,b.Prime)
    (vc : ∀Q∈moduli,∀v∈vs,v.Coprime Q ∧ v.Coprime q)
    (bc : ∀Q∈moduli,∀b∈bs,b.Coprime Q ∧ b.Coprime q) :
    (lo:ℝ)*(∑Q∈moduli,energy q vs bs w Q) ≤
      ((M:ℝ)^2+4*Real.pi*(T+1))*((T.size:ℝ)*((vs.card:ℝ)*(∑b∈bs,(w b)^2))) := by
  let s := range (T+1)
  have ran (v : ℕ) (hv : v∈vs) (b : ℕ) (hb : b∈bs) : v*b∈s :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (size v hv b hb))
  have bound (j : ℕ) (hj : j∈s) : j≤T := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact (beforeDeletion q M lo mpos moduli vs bs s w primes inBand ran T bound vc bc).trans
    (mul_le_mul_of_nonneg_left (coefficientBound vs bs s w vpos denPrime bound ran) (by positivity))

end NativeWeightedRationalSieve
