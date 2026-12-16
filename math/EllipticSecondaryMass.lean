module

public import EllipticAffineVariance

@[expose] public section

/-! Astra 6.2. Average affine-point concentration converts Lenstra's
weighted secondary class count into raw triples for every large prime. -/
noncomputable section
namespace EllipticSecondaryMass
open Finset FastEllipticWeightedSource FastEllipticShortOrbits FastEllipticModelFibres
open EllipticAffineVariance GuardedEllipticTrial GuardedEllipticProbability
open scoped Classical BigOperators FastEllipticShortOrbits FastEllipticModelFibres
variable {q : ℕ} [Fact q.Prime] (P : ℕ→Prop)

theorem coefficients : (Nat.card (Coefficients (ZMod q) P):ℝ) =
    ((q:ℝ)-1)*∑c : Classes (ZMod q) P,weight c := by
  letI (c : Classes (ZMod q) P) : Fintype (Fibre c) := Fintype.ofFinite _
  have eq:=Nat.card_congr (Equiv.sigmaFiberEquiv (classOf (K:=ZMod q) (P:=P))).symm
  change Nat.card (Coefficients (ZMod q) P)=Nat.card (Σc : Classes (ZMod q) P,Fibre c) at eq
  have ids : Nat.card (Coefficients (ZMod q) P)=∑c : Classes (ZMod q) P,Nat.card (Fibre c) := by
    rw [eq];simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]
  rw [ids,Nat.cast_sum,mul_sum]
  exact sum_congr rfl (fun c _=>cardFibre q c)

theorem affine_sum : (Nat.card (Raw (ZMod q) P):ℝ)= ∑z : Coefficients (ZMod q) P,count z.val := by
  rw [cardRaw,Nat.cast_sum]
  apply sum_congr rfl;intro z _
  rw [EllipticAffineVariance.model,cardAffine _ z.2.1]

theorem total (odd : (2:ZMod q)≠0) :
    ((Nat.card (Coefficients (ZMod q) P):ℝ)-4*q)*((q:ℝ)/2) ≤ (Nat.card (Raw (ZMod q) P):ℝ) := by
  let C:=Coefficients (ZMod q) P
  let bad := (univ : Finset C).filter (fun z=>count z.val<(q:ℝ)/2)
  let good := (univ : Finset C) \ bad
  have incl : bad.image Subtype.val ⊆ small q := by
    intro ab h
    obtain ⟨z,hz,rfl⟩:=mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  have card := card_le_card incl
  rw [card_image_of_injective _ Subtype.val_injective] at card
  have badSize := (Nat.cast_le.mpr card : (bad.card:ℝ)≤(small q).card).trans (scarce odd)
  have partition : good.card+bad.card=Nat.card C := by
    change (univ \ bad).card+bad.card=Nat.card C
    rw [card_sdiff_of_subset (subset_univ _),Nat.sub_add_cancel (card_le_card (subset_univ _)),card_univ,Nat.card_eq_fintype_card]
  have sizeR := congrArg (fun n : ℕ=>(n:ℝ)) partition
  push_cast at sizeR
  have big : (Nat.card C:ℝ)-4*q≤good.card := by linarith only [sizeR,badSize]
  have lo (z : C) (h : z∈good) : (q:ℝ)/2≤count z.val := by
    by_contra! less
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,less⟩)
  apply (mul_le_mul_of_nonneg_right big (by positivity : 0≤(q:ℝ)/2)).trans
  rw [affine_sum,←nsmul_eq_mul,←sum_const]
  apply (sum_le_sum lo).trans
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro z _ _;rw [EllipticAffineVariance.model];positivity

theorem large {ct cs : ℝ} (s0 : 0<cs) (source : WeightedClasses ct cs) (q3 : 3<q)
    (r : ℕ) (rp : r.Prime) (room : 2+8/cs≤(q:ℝ)) :
    (cs/8)*(q:ℝ)^3≤(Nat.card {t : Draw (ZMod q) // SecondGood r t}:ℝ) := by
  have odd : (2:ZMod q)≠0 := by
    intro eq
    have dv := (ZMod.natCast_eq_zero_iff 2 q).mp eq
    have le := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  let R:=fun n : ℕ=>n.Coprime r
  have q0 : (0:ℝ)≤q := by positivity
  have q1 : (1:ℝ)≤q := by exact_mod_cast (Fact.out : q.Prime).one_le
  have count := mul_le_mul_of_nonneg_left (source.secondary q q3 r rp) (sub_nonneg.mpr q1)
  change ((q:ℝ)-1)*(cs*q)≤((q:ℝ)-1)*∑c : Classes (ZMod q) R,weight c at count
  rw [←coefficients R] at count
  have mass := total R odd
  have margin : 8≤((q:ℝ)-2)*cs := (div_le_iff₀ s0).mp (by linarith only [room])
  have roomq := mul_le_mul_of_nonneg_right margin q0
  have lower : (cs/4)*(q:ℝ)^2≤(Nat.card (Coefficients (ZMod q) R):ℝ)-4*q := by
    nlinarith only [count,roomq,mul_nonneg (mul_nonneg s0.le q0) q0,mul_nonneg s0.le q0]
  apply le_trans _ ((mul_le_mul_of_nonneg_right lower (by positivity : 0≤(q:ℝ)/2)).trans mass)
  exact le_of_eq (by ring)
end EllipticSecondaryMass
