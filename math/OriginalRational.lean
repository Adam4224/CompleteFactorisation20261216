module

public import ResidueEnergy
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The rational error energy before exceptional environments
are removed, with the actual modular ratios, products and prime moduli. -/
open Finset RationalProjection ResidueEnergy
open scoped BigOperators
namespace OriginalRational

noncomputable def unit (q n : ℕ) : (ZMod q)ˣ :=
  if h : n.Coprime q then ZMod.unitOfCoprime n h else 1

theorem unitVal {q n : ℕ} (h : n.Coprime q) : ((unit q n : (ZMod q)ˣ) : ZMod q) = n := by
  rw [unit, dif_pos h, ZMod.coe_unitOfCoprime]

noncomputable def coords (Q q n : ℕ) := (unit Q n, unit q n)

noncomputable def energy (q : ℕ) [NeZero q] (vs bs : Finset ℕ) (Q : ℕ) : ℝ :=
  if h : Q=0 then 0 else
    letI : NeZero Q := ⟨h⟩
    markedEnergy (vs ×ˢ bs) (fun z => coords Q q z.1 / coords Q q z.2)

noncomputable def multiplicity (vs bs : Finset ℕ) : ℕ → ℝ :=
  hist (vs ×ˢ bs) (fun z => z.1*z.2)

noncomputable def marked (q : ℕ) (vs bs : Finset ℕ) (h : (ZMod q)ˣ) (j : ℕ) : ℝ :=
  if (j:ZMod q) = (h:ZMod q) then multiplicity vs bs j else 0

theorem testHist {X J : Type*} [DecidableEq J] (s : Finset X) (keys : Finset J)
    (key : X → J) (inSet : ∀ x ∈ s, key x ∈ keys) (f : J → ℝ) :
    (∑ j ∈ keys, hist s key j*f j) = ∑ x ∈ s, f (key x) := by
  classical
  simp only [hist,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x hx => by simp [inSet x hx]

theorem productHistogram (Q q : ℕ) (vs bs s : Finset ℕ)
    (range : ∀ v ∈ vs, ∀ b ∈ bs, v*b ∈ s)
    (vc : ∀ v ∈ vs, v.Coprime Q ∧ v.Coprime q)
    (bc : ∀ b ∈ bs, b.Coprime Q ∧ b.Coprime q) (u : (ZMod Q)ˣ) (h : (ZMod q)ˣ) :
    hist (vs ×ˢ bs) (fun z => coords Q q z.1 * coords Q q z.2) (u,h) =
      countAt Q s (marked q vs bs h) (u:ZMod Q) := by
  classical
  let test (j : ℕ) : ℝ := if (j:ZMod Q)=(u:ZMod Q) ∧ (j:ZMod q)=(h:ZMod q) then 1 else 0
  have all (z : ℕ × ℕ) (hz : z ∈ vs ×ˢ bs) := range z.1 (mem_product.mp hz).1 z.2 (mem_product.mp hz).2
  have transfer := testHist (vs ×ˢ bs) s (fun z : ℕ × ℕ => z.1*z.2) all test
  calc
    _ = ∑ z ∈ vs ×ˢ bs, test (z.1*z.2) := by
      unfold hist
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
      · simp only [if_neg e,test,if_neg (mt same.mpr e)]
    _ = ∑ j ∈ s, multiplicity vs bs j*test j := transfer.symm
    _ = _ := by
      apply sum_congr rfl; intro j _
      by_cases eQ : (j:ZMod Q)=(u:ZMod Q) <;> by_cases eq : (j:ZMod q)=(h:ZMod q) <;>
        simp [marked,test,eQ,eq]

theorem overUnits {m : ℕ} [NeZero m] (f : ZMod m → ℝ) (hz : ∀ x, 0≤f x) :
    (∑ u : (ZMod m)ˣ, f (u:ZMod m)) ≤ ∑ z : ZMod m, f z := by
  let us := (univ : Finset (ZMod m)ˣ).image (fun u : (ZMod m)ˣ => (u:ZMod m))
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ us) (fun x _ _ => hz x)
  rw [show (∑ z ∈ us, f z) = ∑ u : (ZMod m)ˣ, f (u:ZMod m) from
    sum_image (fun _ _ _ _ e => Units.ext e)] at h
  exact h

theorem oneModulus (Q q : ℕ) [NeZero Q] [NeZero q] (vs bs s : Finset ℕ)
    (range : ∀ v ∈ vs, ∀ b ∈ bs, v*b ∈ s)
    (vc : ∀ v ∈ vs, v.Coprime Q ∧ v.Coprime q)
    (bc : ∀ b ∈ bs, b.Coprime Q ∧ b.Coprime q) :
    (Q:ℝ) * energy q vs bs Q ≤
    ∑ h : (ZMod q)ˣ, ∑ k ∈ Ico 1 Q,
      ‖AdditiveSieve.poly s (fun j => ((marked q vs bs h j):ℂ)) ((k:ℝ)/Q)‖^2 := by
  rw [energy,dif_neg (NeZero.ne Q),markedRatioToProduct,markedEnergy,mul_sum]
  apply sum_le_sum
  intro h _
  rw [← marginal]
  have lookup := fun u => productHistogram Q q vs bs s range vc bc u h
  simp_rw [lookup]
  let a := marked q vs bs h
  let c := (∑ j ∈ s,a j)/(Q:ℝ)
  have min := meanMinimizes (fun u : (ZMod Q)ˣ => countAt Q s a (u:ZMod Q)) c
  have lift := overUnits (fun u : ZMod Q => (countAt Q s a u-c)^2) (fun _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (min.trans lift) (Nat.cast_nonneg Q)).trans_eq (nonzeroFrequencies Q s a)

theorem coefficientEnergy (q : ℕ) [NeZero q] (vs bs s : Finset ℕ) :
    (∑ h : (ZMod q)ˣ, ∑ j ∈ s, ‖((marked q vs bs h j):ℂ)‖^2) ≤
      ∑ j ∈ s, (multiplicity vs bs j)^2 := by
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  let part (u : ZMod q) : ℝ := if (j:ZMod q)=u then (multiplicity vs bs j)^2 else 0
  calc
    _ = ∑ h : (ZMod q)ˣ, part h := by
      apply sum_congr rfl; intro h _
      by_cases e : (j:ZMod q)=(h:ZMod q) <;> simp [marked,part,e,Complex.norm_real,Real.norm_eq_abs,_root_.sq_abs]
    _ ≤ ∑ u : ZMod q, part u := overUnits part (fun u => by dsimp only [part]; split <;> positivity)
    _ = _ := by simp [part]

theorem nonnegative (q : ℕ) [NeZero q] (vs bs : Finset ℕ) (Q : ℕ) : 0≤energy q vs bs Q := by
  unfold energy
  split
  · exact le_rfl
  · next hn =>
      letI : NeZero Q := ⟨hn⟩
      apply sum_nonneg; intro _ _; apply sum_nonneg; intro _ _; exact sq_nonneg _

/-- Exact full-law error estimate. Both the marked residue and the
sampling prime vary. Each `energy` integrates every unit ratio at that prime. -/
theorem beforeDeletion (q : ℕ) [NeZero q] (M lo : ℕ) (mpos : 0<M) (moduli vs bs s : Finset ℕ)
    (primes : ∀ Q ∈ moduli, Q.Prime) (inBand : ∀ Q ∈ moduli, lo≤Q ∧ Q≤M)
    (range : ∀ v ∈ vs, ∀ b ∈ bs, v*b ∈ s) (T : ℕ) (bound : ∀ j ∈ s, j≤T)
    (vc : ∀ Q ∈ moduli, ∀ v ∈ vs, v.Coprime Q ∧ v.Coprime q)
    (bc : ∀ Q ∈ moduli, ∀ b ∈ bs, b.Coprime Q ∧ b.Coprime q) :
    (lo:ℝ) * (∑ Q ∈ moduli, energy q vs bs Q) ≤
      ((M:ℝ)^2+4*Real.pi*(T+1)) * ∑ j ∈ s, (multiplicity vs bs j)^2 := by
  let E (h : (ZMod q)ˣ) (Q : ℕ) :=
    ∑ k ∈ Ico 1 Q, ‖AdditiveSieve.poly s (fun j => (marked q vs bs h j:ℂ)) ((k:ℝ)/Q)‖^2
  let C : ℝ := (M:ℝ)^2+4*Real.pi*(T+1)
  calc
    _ = ∑ Q ∈ moduli, (lo:ℝ)*energy q vs bs Q := mul_sum _ _ _
    _ ≤ ∑ Q ∈ moduli, ∑ h : (ZMod q)ˣ, E h Q := by
      apply sum_le_sum; intro Q hQ
      letI : NeZero Q := ⟨(primes Q hQ).ne_zero⟩
      have le : (lo:ℝ) ≤ Q := by exact_mod_cast (inBand Q hQ).1
      exact (mul_le_mul_of_nonneg_right le (nonnegative _ _ _ _)).trans
        (oneModulus Q q vs bs s range (vc Q hQ) (bc Q hQ))
    _ = ∑ h : (ZMod q)ˣ, ∑ Q ∈ moduli, E h Q := sum_comm
    _ ≤ ∑ h : (ZMod q)ˣ, C * (∑ j ∈ s, ‖(marked q vs bs h j : ℂ)‖^2) := by
      apply sum_le_sum; intro h _
      exact PrimeSieve.primeLargeSieve M mpos moduli primes (fun Q hQ => (inBand Q hQ).2) s _ T bound
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (coefficientEnergy q vs bs s) (by dsimp only [C]; positivity)


theorem multiplicityCard (vs bs : Finset ℕ) (j : ℕ) :
    multiplicity vs bs j = (((vs ×ˢ bs).filter (fun z : ℕ × ℕ => z.1*z.2=j)).card : ℝ) := by
  unfold multiplicity hist
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem multiplicitySize {T : ℕ} (vs bs : Finset ℕ) (pos : ∀ v ∈ vs, 0<v)
    (primes : ∀ b ∈ bs, b.Prime) (j : ℕ) (jt : j≤T) :
    multiplicity vs bs j ≤ T.size := by
  classical
  rw [multiplicityCard]
  let fibre := (vs ×ˢ bs).filter (fun z : ℕ × ℕ => z.1*z.2=j)
  have fromF (z : ℕ × ℕ) (hz : z ∈ fibre) : 0 < z.1 ∧ z.2.Prime ∧ z.1*z.2=j :=
    ⟨pos _ (mem_product.mp (mem_filter.mp hz).1).1,primes _ (mem_product.mp (mem_filter.mp hz).1).2,
      (mem_filter.mp hz).2⟩
  by_cases nonempty : fibre.Nonempty
  · obtain ⟨z,hz⟩ := nonempty
    obtain ⟨za,zb,zj⟩ := fromF z hz
    have jp : 0<j := zj ▸ Nat.mul_pos za zb.pos
    have subset : fibre.image Prod.snd ⊆ j.primeFactors := by
      intro b hb
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      obtain ⟨_,p,eq⟩ := fromF w hw
      exact Nat.mem_primeFactors.mpr ⟨p,eq ▸ dvd_mul_left w.2 w.1,jp.ne'⟩
    have inj : Set.InjOn Prod.snd (fibre:Set (ℕ × ℕ)) := by
      rintro ⟨v,b⟩ h1 ⟨v',b'⟩ h2 eq
      change b=b' at eq; subst b'
      obtain ⟨_,pb,j1⟩ := fromF _ h1
      obtain ⟨_,_,j2⟩ := fromF _ h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right pb.pos (j1.trans j2.symm)) rfl
    have cd := card_le_card subset
    rw [card_image_of_injOn inj] at cd
    have factors : 2^j.primeFactors.card ≤ j := by
      apply le_trans _ (Nat.le_of_dvd jp (Nat.prod_primeFactors_dvd j))
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun k hk => (Nat.prime_of_mem_primeFactors hk).two_le)
    have bound := cd.trans (Nat.lt_size.mpr (factors.trans jt)).le
    exact_mod_cast bound
  · have empt : fibre=∅ := not_nonempty_iff_eq_empty.mp nonempty
    change (fibre.card : ℝ) ≤ _; simp [empt]

theorem totalMultiplicity (vs bs s : Finset ℕ) (range : ∀ v ∈ vs, ∀ b ∈ bs, v*b ∈ s) :
    (∑ j ∈ s, multiplicity vs bs j) = (vs.card:ℝ)*bs.card := by
  have trans := testHist (vs ×ˢ bs) s (fun z : ℕ × ℕ => z.1*z.2)
    (fun z hz => range _ (mem_product.mp hz).1 _ (mem_product.mp hz).2) (fun _ => (1:ℝ))
  simpa [multiplicity,card_product] using trans

/-- Every coefficient is bounded by the bit length of the product endpoint.
This uses primeness of the actual denominator, even if its allowed interval
has been shortened for a grid cell. -/
theorem originalEnergy (q : ℕ) [NeZero q] (M lo : ℕ) (mpos : 0<M) (moduli vs bs : Finset ℕ)
    (primes : ∀ Q ∈ moduli, Q.Prime) (inBand : ∀ Q ∈ moduli, lo≤Q ∧ Q≤M)
    (T : ℕ) (size : ∀ v ∈ vs, ∀ b ∈ bs, v*b ≤ T) (vpos : ∀ v ∈ vs, 0<v)
    (denPrime : ∀ b ∈ bs, b.Prime)
    (vc : ∀ Q ∈ moduli, ∀ v ∈ vs, v.Coprime Q ∧ v.Coprime q)
    (bc : ∀ Q ∈ moduli, ∀ b ∈ bs, b.Coprime Q ∧ b.Coprime q) :
    (lo:ℝ) * (∑ Q ∈ moduli, energy q vs bs Q) ≤
      ((M:ℝ)^2+4*Real.pi*(T+1)) * (T.size*(vs.card:ℝ)*bs.card) := by
  let s := Finset.range (T+1)
  have ran (v) (hv : v ∈ vs) (b) (hb : b ∈ bs) : v*b ∈ s := mem_range.mpr (by have := size v hv b hb; omega)
  have bound (j) (hj : j ∈ s) : j≤T := Nat.lt_succ_iff.mp (mem_range.mp hj)
  apply (beforeDeletion q M lo mpos moduli vs bs s primes inBand ran T bound vc bc).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_assoc, ← totalMultiplicity vs bs s ran, mul_sum]
  apply sum_le_sum
  intro j hj
  rw [sq]
  exact mul_le_mul_of_nonneg_right (multiplicitySize vs bs vpos denPrime j (bound j hj))
    (by rw [multiplicityCard]; positivity)

end OriginalRational
#print axioms OriginalRational.oneModulus
#print axioms OriginalRational.beforeDeletion
#print axioms OriginalRational.originalEnergy
