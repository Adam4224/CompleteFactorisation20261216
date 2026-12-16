module

public import KalaiCappedDraw
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Astra 6.2. From the three completed factored draws to the actual
indexed dyadic coefficient proposal. -/

noncomputable section
namespace KalaiDyadicProposal
open Finset KalaiCappedDraw
open scoped BigOperators Classical

@[ext] structure Decomposition (a : ℕ) where
  d : ℕ
  u : ℕ
  v : ℕ
  b : ℕ
  hd : 0 < d
  hu : 0 < u
  hv : 0 < v
  hb : 0 < b
  bd : b ≤ d
  product : d ^ 2 * u * v = a

/-- One outcome of the printed indexed tape, after its range and index
tests, with given proposed coefficient `a`. The cap `a ≤ L` is tested
separately and its arithmetic consequence here is `a ≤ 2^K`. -/
@[ext] structure Proposal (K a : ℕ) extends Decomposition a where
  i : ℕ
  j : ℕ
  budget : 2 * i + j ≤ K
  d_lower : 2 ^ i ≤ d
  d_upper : d < 2 ^ (i + 1)
  u_lower : 2 ^ j ≤ u
  u_upper : u < 2 ^ (j + 1)
  v_upper : v ≤ 2 ^ (K - 2 * i - j)

theorem index_in_draw {K a : ℕ} (x : Proposal K a) : x.b ≤ 2 ^ (x.i + 1) :=
  x.bd.trans x.d_upper.le

def lift {K a : ℕ} (hcap : a ≤ 2 ^ K) (x : Decomposition a) : Proposal K a := by
  let i := Nat.log 2 x.d
  let j := Nat.log 2 x.u
  have idl : 2 ^ i ≤ x.d := Nat.pow_log_le_self 2 x.hd.ne'
  have iul : 2 ^ j ≤ x.u := Nat.pow_log_le_self 2 x.hu.ne'
  have hs : (2 : ℕ) ^ (2 * i + j) ≤ x.d ^ 2 * x.u := by
    rw [pow_add, pow_mul']
    exact Nat.mul_le_mul (Nat.pow_le_pow_left idl 2) iul
  have hp : (2 : ℕ) ^ (2 * i + j) * x.v ≤ 2 ^ K :=
    (Nat.mul_le_mul_right x.v hs).trans (x.product.symm ▸ hcap)
  have hk : 2 * i + j ≤ K := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    exact (Nat.le_mul_of_pos_right _ x.hv).trans hp
  have exponents : 2 * i + j + (K - 2 * i - j) = K := by omega
  have hv : x.v ≤ 2 ^ (K - 2 * i - j) := by
    exact Nat.le_of_mul_le_mul_left
      (by simpa only [← pow_add, exponents] using hp)
      (by positivity : 0 < (2 : ℕ) ^ (2 * i + j))
  exact ⟨x, i, j, hk, idl, Nat.lt_pow_succ_log_self (by decide) _, iul,
    Nat.lt_pow_succ_log_self (by decide) _, hv⟩

def proposed_decompositions (K a : ℕ) (hcap : a ≤ 2 ^ K) :
    Proposal K a ≃ Decomposition a where
  toFun := Proposal.toDecomposition
  invFun := lift hcap
  left_inv x := by
    apply Proposal.ext <;> try rfl
    · exact Nat.log_eq_of_pow_le_of_lt_pow x.d_lower x.d_upper
    · exact Nat.log_eq_of_pow_le_of_lt_pow x.u_lower x.u_upper
  right_inv _ := rfl

def squareDivisors (a : ℕ) : Finset ℕ := a.divisors.filter (fun d => d ^ 2 ∣ a)

def indexed (a : ℕ) := Σ d : { d // d ∈ squareDivisors a },
  {u // u ∈ (a / d.val ^ 2).divisors} × Fin d.val

instance (a : ℕ) : Fintype (indexed a) := by
  unfold indexed
  infer_instance

def multiplicity (a : ℕ) : ℕ :=
  ∑ d ∈ squareDivisors a, d * (a / d ^ 2).divisors.card

theorem square_dvd {a d : ℕ} (h : d ∈ squareDivisors a) : d ^ 2 ∣ a :=
  (mem_filter.mp h).2

theorem square_pos {a d : ℕ} (h : d ∈ squareDivisors a) : 0 < d := by
  obtain ⟨hd, ha⟩ := Nat.mem_divisors.mp (mem_filter.mp h).1
  exact Nat.pos_of_ne_zero (fun hn => ha (by simpa [hn] using hd))

theorem quotient_product {a : ℕ} (x : Decomposition a) :
    a / x.d ^ 2 = x.u * x.v := by
  calc
    a / x.d ^ 2 = (x.d ^ 2 * x.u * x.v) / x.d ^ 2 :=
      congrArg (fun n => n / x.d ^ 2) x.product.symm
    _ = x.u * x.v := by rw [mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos x.hd)]

def toIndexed {a : ℕ} (x : Decomposition a) : indexed a := by
  have da : x.d ^ 2 ∣ a := ⟨x.u * x.v, by rw [← mul_assoc, x.product]⟩
  have ha : a ≠ 0 := x.product ▸
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos x.hd) x.hu) x.hv).ne'
  have dd : x.d ∣ a := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans da
  have hdiv := quotient_product x
  exact ⟨⟨x.d, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dd, ha⟩, da⟩⟩,
    ⟨x.u, Nat.mem_divisors.mpr ⟨hdiv ▸ dvd_mul_right _ _, hdiv ▸ (Nat.mul_pos x.hu x.hv).ne'⟩⟩,
    ⟨x.b - 1, by have := x.bd; have := x.hb; change x.b - 1 < x.d; omega⟩⟩

def ofIndexed {a : ℕ} (x : indexed a) : Decomposition a := by
  obtain ⟨⟨d, hd⟩, ⟨u, hu⟩, b⟩ := x
  have du := (Nat.mem_divisors.mp hu).1
  have hn := (Nat.mem_divisors.mp hu).2
  have up : 0 < u := Nat.pos_of_ne_zero (fun hz => hn (by simpa [hz] using du))
  have vp : 0 < (a / d ^ 2) / u :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) du) up
  refine ⟨d, u, (a / d ^ 2) / u, b.val + 1, square_pos hd, up, vp,
    Nat.succ_pos _, b.isLt, ?_⟩
  rw [mul_assoc, mul_comm u, Nat.div_mul_cancel du, mul_comm, Nat.div_mul_cancel (square_dvd hd)]

def decomposition_indices (a : ℕ) : Decomposition a ≃ indexed a where
  toFun := toIndexed
  invFun := ofIndexed
  left_inv x := by
    apply Decomposition.ext <;> try rfl
    · change (a / x.d ^ 2) / x.u = x.v
      rw [quotient_product x, Nat.mul_div_cancel_left _ x.hu]
    · change x.b - 1 + 1 = x.b
      have := x.hb
      omega
  right_inv x := by
    obtain ⟨⟨d, hd⟩, ⟨u, hu⟩, b⟩ := x
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [toIndexed, ofIndexed]

theorem multiplicity_eq_card (a : ℕ) : Fintype.card (indexed a) = multiplicity a := by
  simp [indexed, multiplicity, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_coe, ← sum_attach (s := squareDivisors a)]
  exact sum_congr rfl (fun d _ => Nat.mul_comm _ _)

theorem proposal_count (K a : ℕ) (hcap : a ≤ 2 ^ K) :
    Nat.card (Proposal K a) = multiplicity a := by
  rw [Nat.card_congr ((proposed_decompositions K a hcap).trans (decomposition_indices a)),
    Nat.card_eq_fintype_card, multiplicity_eq_card]

def factoredMass (M b : ℕ) : ℝ :=
  if b ∈ Icc 1 M then
    ∑' k : ℕ, (1 - KalaiProductLaw.constant M) ^ k *
      (KalaiProductLaw.constant M / (M : ℝ))
  else 0

theorem factored_mass {M b : ℕ} (hb : b ∈ Icc 1 M) :
    factoredMass M b = 1 / (M : ℝ) := by
  rw [factoredMass, if_pos hb]
  exact (eventual_output M b hb).tsum_eq

def bandUpper (i : ℕ) : ℕ := 2 ^ (i + 1) - 1
def band (i : ℕ) : Finset ℕ := Icc (2 ^ i) (bandUpper i)

theorem band_card (i : ℕ) : (band i).card = 2 ^ i := by
  rw [band, Nat.card_Icc, bandUpper, pow_succ]
  have h : 0 < 2 ^ i := by positivity
  omega

private theorem band_subset (i : ℕ) : band i ⊆ Icc 1 (bandUpper i) := by
  intro b hb
  obtain ⟨hl, hu⟩ := mem_Icc.mp hb
  exact mem_Icc.mpr ⟨(Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hl, hu⟩

/-- Conditioning the completed Kalai draw on the dyadic lower bound. -/
def bandMass (i b : ℕ) : ℝ :=
  if b ∈ band i then factoredMass (bandUpper i) b /
    (∑ c ∈ band i, factoredMass (bandUpper i) c) else 0

theorem band_mass {i b : ℕ} (hb : b ∈ band i) :
    bandMass i b = 1 / (2 : ℝ) ^ i := by
  have hsum : (∑ c ∈ band i, factoredMass (bandUpper i) c) =
      (2 : ℝ) ^ i * (1 / (bandUpper i : ℝ)) := by
    rw [sum_congr rfl (fun _ hc => factored_mass (band_subset i hc)), sum_const,
      nsmul_eq_mul, band_card, Nat.cast_pow]
    norm_num
  have hupper : 0 < bandUpper i := (mem_Icc.mp (band_subset i hb)).1.trans
    (mem_Icc.mp (band_subset i hb)).2
  rw [bandMass, if_pos hb, factored_mass (band_subset i hb), hsum]
  field_simp [Nat.cast_ne_zero.mpr hupper.ne']

def labels (K : ℕ) : Finset (ℕ × ℕ) :=
  (range (K + 1) ×ˢ range (K + 1)).filter (fun p => 2 * p.1 + p.2 ≤ K)

theorem labels_nonempty (K : ℕ) : (labels K).Nonempty := by
  exact ⟨(0, 0), by simp [labels]⟩

theorem mem_labels {K i j : ℕ} : (i, j) ∈ labels K ↔ 2 * i + j ≤ K := by
  simp [labels]
  omega

def denominator (K : ℕ) : ℝ := ((labels K).card : ℝ) * (2 : ℝ) ^ (K + 1)

private theorem denominator_pos (K : ℕ) : 0 < denominator K :=
  mul_pos (Nat.cast_pos.mpr (card_pos.mpr (labels_nonempty K))) (by positivity)

/-- Probability of the printed tape atom, using fresh completed factored
draws, the uniformly chosen pair, and the independent index. -/
def tapeMass {K a : ℕ} (x : Proposal K a) : ℝ :=
  (1 / ((labels K).card : ℝ)) *
    bandMass x.i x.d * bandMass x.j x.u *
    factoredMass (2 ^ (K - 2 * x.i - x.j)) x.v *
    (1 / (2 : ℝ) ^ (x.i + 1))

theorem tape_mass {K a : ℕ} (x : Proposal K a) :
    tapeMass x = 1 / denominator K := by
  have hd : x.d ∈ band x.i := mem_Icc.mpr ⟨x.d_lower, by
    unfold bandUpper
    have := x.d_upper
    omega⟩
  have hu : x.u ∈ band x.j := mem_Icc.mpr ⟨x.u_lower, by
    unfold bandUpper
    have := x.u_upper
    omega⟩
  have hv : x.v ∈ Icc 1 (2 ^ (K - 2 * x.i - x.j)) :=
    mem_Icc.mpr ⟨x.hv, x.v_upper⟩
  have he : x.i + x.j + (K - 2 * x.i - x.j) + (x.i + 1) = K + 1 := by
    have := x.budget
    omega
  have hp : (2 : ℝ) ^ x.i * 2 ^ x.j * 2 ^ (K - 2 * x.i - x.j) * 2 ^ (x.i + 1)
      = 2 ^ (K + 1) := by rw [← pow_add, ← pow_add, ← pow_add, he]
  have hB : ((labels K).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_pos.mpr (labels_nonempty K)) : (0 : ℝ) < _).ne'
  rw [tapeMass, band_mass hd, band_mass hu, factored_mass hv, Nat.cast_pow,
    Nat.cast_ofNat, denominator, ← hp]
  field_simp [hB]

def coefficientMass (K a : ℕ) (hcap : a ≤ 2 ^ K) : ℝ :=
  ∑ x : indexed a, tapeMass ((proposed_decompositions K a hcap).symm
    ((decomposition_indices a).symm x))

theorem coefficient_mass (K a : ℕ) (hcap : a ≤ 2 ^ K) :
    coefficientMass K a hcap = (multiplicity a : ℝ) / denominator K := by
  simp only [coefficientMass, tape_mass, sum_const, card_univ,
    multiplicity_eq_card, nsmul_eq_mul, mul_one_div]

def rootMass (K a s : ℕ) (hcap : a ≤ 2 ^ K) : ℝ :=
  coefficientMass K a hcap * ((s : ℝ) / (4 * (multiplicity a : ℝ))) * (1 / (s : ℝ))

/-- Any particular root among the `s` uniform roots has the same tape mass,
after the printed count-dependent coin. The bound on `s` licenses the coin. -/
theorem thinned_root_mass (K a s : ℕ) (hcap : a ≤ 2 ^ K) (hs : 0 < s)
    (hsBound : s ≤ 4 * multiplicity a) :
    rootMass K a s hcap = 1 / (4 * denominator K) := by
  have hW : 0 < multiplicity a := by
    by_contra! h
    have hzero : multiplicity a = 0 := by omega
    simp [hzero] at hsBound
    omega
  rw [rootMass, coefficient_mass]
  field_simp [(denominator_pos K).ne', Nat.cast_ne_zero.mpr hW.ne',
    Nat.cast_ne_zero.mpr hs.ne']

end KalaiDyadicProposal

#print axioms KalaiDyadicProposal.proposed_decompositions
#print axioms KalaiDyadicProposal.proposal_count
#print axioms KalaiDyadicProposal.band_mass
#print axioms KalaiDyadicProposal.coefficient_mass
#print axioms KalaiDyadicProposal.thinned_root_mass
