-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0460
public import DZ436.P0434
public import DZ436.P0228
public import DZ436.P0327
public import DZ436.P0442

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ExteriorFrequencyBranchCoordinates
section








namespace DedekindZetaZeroFree.ThetaBranch
noncomputable section
open scoped NumberField BigOperators Classical
open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

def order (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) : ℤ :=
  -WithZero.log (p.valuation F (x : F))

def support (I : Ideal (𝓞 F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (idealPrimeSupport I).preimage HeightOneSpectrum.asIdeal
    HeightOneSpectrum.asIdeal_injective.injOn

abbrev ExteriorPrime (A : SArithmeticData F) :=
  {p : HeightOneSpectrum (𝓞 F) // p ∉ A.Sf}

def primeIdeal (A : SArithmeticData F) (p : ExteriorPrime A) : A.Exterior := by
  refine ⟨p.val.asIdeal, p.val.ne_bot, ?_⟩
  apply (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mpr
  intro v hv
  apply p.val.isMaximal.coprime_of_ne v.isMaximal
  intro h
  exact p.property (HeightOneSpectrum.asIdeal_injective h ▸ hv)

structure AllowedRecipe (A : SArithmeticData F) where
  B : Subgroup A.V
  complement : IsCompl A.E B
  unit_kernel : A.U ⊓ (ThetaReflectionData.rationalClass A).ker =
    ThetaReflectionData.rationalGamma A
  generator : A.Exterior → Fˣ
  generates : ∀ I : A.Exterior, ∃ r : A.R,
    A.Generates I r ∧ (generator I : F) = (r : F)
  allowed : ∀ I : A.Exterior, ThetaReflectionData.rationalClass A (generator I) ∈ B

structure UnitRepresentatives (A : SArithmeticData F) where
  representative : A.UnitQuotient → A.U
  represents : ∀ ε : A.UnitQuotient,
    QuotientGroup.mk (representative ε) = ε

def IsUnitResidue (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ)
    (t : DHCubic.Residue F p) : Prop :=
  ∃ a b : 𝓞 F, a ∉ p.asIdeal ∧ b ∉ p.asIdeal ∧
    (x : F) = (a : F) / ((b : 𝓞 F) : F) ∧
    t = Ideal.Quotient.mk p.asIdeal a / Ideal.Quotient.mk p.asIdeal b

theorem existsUnique_unitResidue (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ)
    (hx : order p x = 0) : ∃! t, IsUnitResidue p x t := by
  have hval : p.valuation F (x : F) = 1 := by
    have hlog : WithZero.log (p.valuation F (x : F)) = 0 := by
      simpa only [order, neg_eq_zero] using hx
    have hn : p.valuation F (x : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
    rw [← WithZero.exp_log hn, hlog, WithZero.exp_zero]
  obtain ⟨a, b, hab⟩ := p.exists_primeCompl_mul_eq_of_integer (x : F) hval.le
  have hb : (b : 𝓞 F) ∉ p.asIdeal := b.property
  have hbF : ((b : 𝓞 F) : F) ≠ 0 := by
    exact_mod_cast (fun h => hb (h ▸ p.asIdeal.zero_mem) : (b : 𝓞 F) ≠ 0)
  have ha : a ∉ p.asIdeal := by
    apply p.valuation_eq_one_iff_notMem (K := F).mp
    rw [← hab, map_mul, hval, p.valuation_eq_one_iff_notMem (K := F).mpr hb, one_mul]
  have hxdiv : (x : F) = (a : F) / ((b : 𝓞 F) : F) := (eq_div_iff hbF).mpr hab
  refine ⟨Ideal.Quotient.mk p.asIdeal a / Ideal.Quotient.mk p.asIdeal b,
    ⟨a, b, ha, hb, hxdiv, rfl⟩, ?_⟩
  intro t ht
  obtain ⟨c, d, hc, hd, hxcd, ht⟩ := ht
  rw [ht]
  have hdF : (d : F) ≠ 0 := by
    exact_mod_cast (fun h => hd (h ▸ p.asIdeal.zero_mem) : d ≠ 0)
  have hac : a * d = c * b := by
    apply NumberField.RingOfIntegers.ext
    exact (div_eq_div_iff hbF hdF).mp (hxdiv.symm.trans hxcd)
  apply (div_eq_div_iff
    (fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h))
    (fun h => hb (Ideal.Quotient.eq_zero_iff_mem.mp h))).mpr
  simpa only [map_mul] using congrArg (Ideal.Quotient.mk p.asIdeal) hac.symm

def unitResidue (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) : DHCubic.Residue F p :=
  if hx : order p x = 0 then (existsUnique_unitResidue p x hx).exists.choose else 0

theorem unitResidue_ne_zero (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ)
    (hx : order p x = 0) : unitResidue p x ≠ 0 := by
  have ht : IsUnitResidue p x (unitResidue p x) := by
    simpa only [unitResidue, dif_pos hx] using (existsUnique_unitResidue p x hx).exists.choose_spec
  obtain ⟨a, b, ha, hb, _, ht⟩ := ht
  rw [ht]
  apply div_ne_zero
  · exact fun h => ha ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  · exact fun h => hb ((Ideal.Quotient.eq_zero_iff_mem).mp h)

def residueCharacter (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) : MulChar (DHCubic.Residue F p.val) ℂ :=
  ((DHCubic.existsUnique_normalizedSextic F A p.val p.property).exists.choose).ringHomComp
    (σ.comp (algebraMap (𝓞 F) F))

def symbol (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x : Fˣ) : ℂ :=
  residueCharacter A σ p (unitResidue p.val x)

structure RowFactorization (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) where
  rowIdeal : A.Exterior
  h : A.Exterior
  d : A.Exterior
  powerful : Powerful h.val
  squarefree : Squarefree d.val
  coprime : h.val ⊔ d.val = ⊤
  factorization : rowIdeal.val = h.val * d.val
  row_generates : A.Generates rowIdeal m.val
  epsilon : A.U
  row_eq : ThetaReflectionData.rowUnit A m = epsilon.val * G.generator rowIdeal

def rowIndex (A : SArithmeticData F) (m : ThetaReflectionData.Row A)
    (p : HeightOneSpectrum (𝓞 F)) : Fin 6 :=
  ⟨(order p (ThetaReflectionData.rowUnit A m) % 6).toNat, by omega⟩

structure Branch (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) where
  f : A.Exterior
  squarefree : Squarefree f.val
  divides_radical : f.val ∣ idealRadical D.h.val
  mandatory : ∀ p ∈ support D.h.val, rowIndex A m p ≠ 0 → p ∈ support f.val

structure Coordinates (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) where
  epsilon : A.UnitQuotient
  a : A.Exterior
  c : A.Exterior
  n : A.Exterior
  a_supported : IdealSupportedOn a.val b.f.val
  a_exponents : ∀ p ∈ support b.f.val,
    idealPrimeExponent p.asIdeal a.val % 3 = 0 ∨
      idealPrimeExponent p.asIdeal a.val % 3 = 1
  c_squarefree : Squarefree c.val
  coprime : (c.val * n.val) ⊔ (D.d.val * b.f.val) = ⊤

def coordinateRepresentative (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (v : Coordinates A G m D b) : Fˣ :=
  (U.representative v.epsilon).val * G.generator v.a * G.generator v.c *
    G.generator v.n ^ 3 / (G.generator D.d * G.generator b.f) ^ 2

def coordinateFrequency (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (v : Coordinates A G m D b) : ThetaReflectionData.Frequency A :=
  QuotientGroup.mk (coordinateRepresentative A G U m D b v)

def Supported (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (ν : ThetaReflectionData.Frequency A) : Prop :=
  ∃ x : Fˣ, QuotientGroup.mk x = ν ∧
    (∀ p ∈ support D.d.val, order p x = -2) ∧
    (∀ p ∈ support b.f.val, 0 ≤ order p x + 2 ∧
      ((order p x + 2) % 3 = 0 ∨ (order p x + 2) % 3 = 1)) ∧
    (∀ p : ExteriorPrime A, p.val ∉ support D.d.val → p.val ∉ support b.f.val →
      0 ≤ order p.val x ∧ (order p.val x % 3 = 0 ∨ order p.val x % 3 = 1))

theorem support_outside (A : SArithmeticData F) (I : A.Exterior)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∈ support I.val) : p ∉ A.Sf := by
  have hfac : p.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors I.val := by
    simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hp
  have hIp : I.val ≤ p.asIdeal := (Ideal.mem_normalizedFactors_iff I.property.1).mp hfac |>.2
  intro hSf
  have hcS : A.cS ≤ p.asIdeal := by
    exact Ideal.IsPrime.prod_le p.isPrime |>.mpr ⟨p, hSf, le_rfl⟩
  have htop : (⊤ : Ideal (𝓞 F)) ≤ p.asIdeal := by
    rw [← I.property.2]
    exact sup_le hIp hcS
  exact p.isPrime.ne_top (top_le_iff.mp htop)

private theorem order_mul (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
    order p (x * y) = order p x + order p y := by
  simp only [order, Units.val_mul, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
    ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]

private theorem order_zpow (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) (n : ℤ) :
    order p (x ^ n) = n * order p x := by
  simp only [order, Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow,
    smul_eq_mul]
  ring

private theorem order_unit (A : SArithmeticData F) (p : ExteriorPrime A) (u : A.U) :
    order p.val u.val = 0 := by
  have hv : p.val.valuation F (u.val : F) = 1 := by
    exact u.property p.val p.property
  simp [order, hv]

 def boundIdeal (A : SArithmeticData F)
    (p : ExteriorPrime A) (n : ℕ) : Ideal A.R where
  carrier := {a | p.val.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change p.val.valuation F ((a : F) + (b : F)) ≤ _
    exact (ValuationClass.map_add_le_max _ _ _).trans (max_le ha hb)
  smul_mem' := by
    intro a b hb
    change p.val.valuation F ((a : F) * (b : F)) ≤ _
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (a.property p.val p.property) zero_le).trans (by simpa using hb)

theorem generator_order (A : SArithmeticData F) (G : AllowedRecipe A)
    (I : A.Exterior) (p : ExteriorPrime A) :
    order p.val (G.generator I) = idealPrimeExponent p.val.asIdeal I.val := by
  classical
  let n := idealPrimeExponent p.val.asIdeal I.val
  have hdvd (k : ℕ) : p.val.asIdeal ^ k ∣ I.val ↔ k ≤ n := by
    rw [pow_dvd_iff_le_emultiplicity,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors p.val.irreducible I.property.1]
    simp [n, idealPrimeExponent]
  have hIn : I.val ≤ p.val.asIdeal ^ n := Ideal.dvd_iff_le.mp ((hdvd n).mpr le_rfl)
  have hnot : ¬ I.val ≤ p.val.asIdeal ^ (n + 1) := by
    rw [← Ideal.dvd_iff_le, hdvd]; omega
  obtain ⟨r, hr, he⟩ := G.generates I
  have hmap : A.extendIdeal I ≤ boundIdeal A p n := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change p.val.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))
    rw [p.val.valuation_of_algebraMap]
    exact (p.val.intValuation_le_pow_iff_mem a n).mpr (hIn ha)
  have hrv : p.val.valuation F (r : F) ≤ WithZero.exp (-(n : ℤ)) := by
    apply hmap
    rw [← hr.2]
    exact Ideal.subset_span (Set.mem_singleton r)
  obtain ⟨a, ha, han⟩ : ∃ a : 𝓞 F, a ∈ I.val ∧ a ∉ p.val.asIdeal ^ (n + 1) := by
    contrapose! hnot
    exact hnot
  have ham : algebraMap (𝓞 F) A.R a ∈ Ideal.span ({r} : Set A.R) := by
    rw [hr.2]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ham
  have hav : p.val.valuation F (a : F) ≤ p.val.valuation F (r : F) := by
    have hh := congrArg (fun t : A.R => (t : F)) hy
    change (a : F) = (r : F) * (y : F) at hh
    rw [hh, map_mul]
    exact (mul_le_mul_of_nonneg_left (y.property p.val p.property) zero_le).trans (by simp)
  have hrv' : ¬ p.val.valuation F (r : F) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    intro h
    apply han
    apply (p.val.intValuation_le_pow_iff_mem a (n + 1)).mp
    rw [← p.val.valuation_of_algebraMap (K := F)]
    exact hav.trans h
  have hnz : p.val.valuation F (r : F) ≠ 0 := by rw [← he]; exact (Valuation.ne_zero_iff _).mpr (G.generator I).ne_zero
  rw [← WithZero.exp_log hnz, WithZero.exp_le_exp] at hrv hrv'
  change -WithZero.log (p.val.valuation F (G.generator I : F)) = (n : ℤ)
  rw [he]
  push_cast at hrv'
  omega

def supportPrime (A : SArithmeticData F) (I : A.Exterior)
    (p : {p // p ∈ support I.val}) : ExteriorPrime A :=
  ⟨p.val, support_outside A I p.val p.property⟩

def localUnit (A : SArithmeticData F) (G : AllowedRecipe A)
    (p : ExteriorPrime A) (x : Fˣ) : Fˣ :=
  x / G.generator (primeIdeal A p) ^ order p.val x

theorem localUnit_order (A : SArithmeticData F) (G : AllowedRecipe A)
    (p : ExteriorPrime A) (x : Fˣ) : order p.val (localUnit A G p x) = 0 := by
  have hg : order p.val (G.generator (primeIdeal A p)) = 1 := by
    rw [generator_order]
    simp [primeIdeal, idealPrimeExponent,
      UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible]
  rw [localUnit, div_eq_mul_inv, order_mul]
  rw [← zpow_neg_one, order_zpow, order_zpow, hg]
  ring

def gaussTwo (A : SArithmeticData F) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (p : ExteriorPrime A) : ℂ :=
  (Real.sqrt (Fintype.card (DHCubic.Residue F p.val) : ℝ) : ℂ)⁻¹ *
    gaussSum (residueCharacter A σ p ^ 2) (ψ p)

def scalar (A : SArithmeticData F) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (p : ExteriorPrime A) (j : Fin 6) (e : ℕ) : ℂ :=
  sexticReflectedNonzeroDigits (residueCharacter A σ p) (ψ p) j (e : ℤ) 1

def phaseExponent (j : Fin 6) (e : ℕ) : ℕ :=
  (if e = 0 then 8 - j.val else 4 + 2 * e) % 6

def omegaScalar (A : SArithmeticData F) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (p : ExteriorPrime A) : ℂ := scalar A σ ψ p 1 0

def dArgument (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (v : Coordinates A G m D b) (p : ExteriorPrime A) : Fˣ :=
  (U.representative v.epsilon).val * G.generator v.a * G.generator v.c *
    G.generator v.n ^ 3 *
    (G.generator D.d / G.generator (primeIdeal A p)) ^ (-2 : ℤ) *
    G.generator b.f ^ (-2 : ℤ)

def fArgument (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (v : Coordinates A G m D b) (p : ExteriorPrime A) : Fˣ :=
  (U.representative v.epsilon).val *
    (G.generator v.a / G.generator (primeIdeal A p) ^
      idealPrimeExponent p.val.asIdeal v.a.val) *
    G.generator v.c * G.generator v.n ^ 3 * G.generator D.d ^ (-2 : ℤ) *
    (G.generator b.f / G.generator (primeIdeal A p)) ^ (-2 : ℤ)

def cArgument (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (v : Coordinates A G m D b) (p : ExteriorPrime A) : Fˣ :=
  (U.representative v.epsilon).val * G.generator v.a *
    (G.generator v.c / G.generator (primeIdeal A p)) *
    (G.generator D.d * G.generator b.f) ^ (-2 : ℤ)

private lemma mem_support_iff (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (p : HeightOneSpectrum (𝓞 F)) : p ∈ support I ↔ I ≤ p.asIdeal := by
  simp only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset]
  exact Ideal.mem_normalizedFactors_iff hI |>.trans (and_iff_right p.isPrime)
private lemma exponent_zero (I : Ideal (𝓞 F)) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∉ support I) : idealPrimeExponent p.asIdeal I = 0 := by
  apply Multiset.count_eq_zero.mpr
  simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hp
private lemma exponent_one (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hs : Squarefree I)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∈ support I) : idealPrimeExponent p.asIdeal I = 1 := by
  apply Multiset.count_eq_one_of_mem (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI |>.mp hs)
  simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hp
private lemma support_divides (I J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) (h : I ∣ J)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∈ support I) : p ∈ support J := by
  have hI : I ≠ ⊥ := by
    intro hi
    obtain ⟨K, hK⟩ := h
    exact hJ (by simpa [hi] using hK)
  exact (mem_support_iff J hJ p).mpr ((Ideal.dvd_iff_le.mp h).trans ((mem_support_iff I hI p).mp hp))
private lemma support_radical (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (p : HeightOneSpectrum (𝓞 F)) : p ∈ support (idealRadical I) ↔ p ∈ support I := by
  simp only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset]
  rw [← Multiset.count_ne_zero, ← Multiset.count_ne_zero]
  change idealPrimeExponent p.asIdeal (idealRadical I) ≠ 0 ↔
    idealPrimeExponent p.asIdeal I ≠ 0
  rw [idealPrimeExponent_radical I hI _ p.prime]
  by_cases hp : p.asIdeal ∈ idealPrimeSupport I
  · simp only [if_pos hp]
    constructor
    · intro _
      exact Multiset.count_ne_zero.mpr (by simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hp)
    · intro _; norm_num
  · simp only [if_neg hp, ne_eq, not_true_eq_false, false_iff, not_not]
    exact Multiset.count_eq_zero.mpr (by simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hp)
private lemma disjoint_support (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : I ⊔ J = ⊤) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∈ support I) : p ∉ support J := by
  intro hq
  have ht : (⊤ : Ideal (𝓞 F)) ≤ p.asIdeal := by
    rw [← hcop]
    exact sup_le ((mem_support_iff I hI p).mp hp) ((mem_support_iff J hJ p).mp hq)
  exact p.isPrime.ne_top (top_le_iff.mp ht)
private lemma coprime_parts (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) (p : HeightOneSpectrum (𝓞 F)) :
    (p ∈ support D.d.val ∨ p ∈ support b.f.val) →
      p ∉ support v.c.val ∧ p ∉ support v.n.val := by
  intro hp
  have hd : D.d.val * b.f.val ≤ p.asIdeal := by
    rcases hp with hp | hp
    · exact Ideal.mul_le_left.trans ((mem_support_iff _ D.d.property.1 p).mp hp)
    · exact Ideal.mul_le_right.trans ((mem_support_iff _ b.f.property.1 p).mp hp)
  have hcn : v.c.val * v.n.val ⊔ D.d.val * b.f.val = ⊤ := v.coprime
  constructor <;> intro h
  · have ht : (⊤ : Ideal (𝓞 F)) ≤ p.asIdeal := by
      rw [← hcn]; exact sup_le (Ideal.mul_le_left.trans ((mem_support_iff _ v.c.property.1 p).mp h)) hd
    exact p.isPrime.ne_top (top_le_iff.mp ht)
  · have ht : (⊤ : Ideal (𝓞 F)) ≤ p.asIdeal := by
      rw [← hcn]; exact sup_le (Ideal.mul_le_right.trans ((mem_support_iff _ v.n.property.1 p).mp h)) hd
    exact p.isPrime.ne_top (top_le_iff.mp ht)
private lemma supported_a (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∉ support b.f.val) : p ∉ support v.a.val := by
  intro ha
  apply hp
  simpa only [support, Finset.mem_preimage] using v.a_supported
    (show p.asIdeal ∈ idealPrimeSupport v.a.val by
      simpa only [support, Finset.mem_preimage] using ha)
private lemma f_in_h (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∈ support b.f.val) : p ∈ support D.h.val := by
  exact (support_radical _ D.h.property.1 p).mp
    (support_divides _ _ (idealRadical_squarefree_nonzero _ D.h.property.1).2 b.divides_radical p hp)
private lemma mul_order (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
    order p (x * y) = order p x + order p y := by
  simp only [order, Units.val_mul, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
    ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]
private lemma zpow_order (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) (n : ℤ) :
    order p (x ^ n) = n * order p x := by
  simp only [order, Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring
private lemma unit_order (A : SArithmeticData F) (p : ExteriorPrime A) (u : A.U) :
    order p.val u.val = 0 := by
  simp [order, u.property p.val p.property]
private lemma div_order (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
    order p (x / y) = order p x - order p y := by
  rw [div_eq_mul_inv, mul_order, ← zpow_neg_one, zpow_order]; ring
private lemma pow_order (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) (n : ℕ) :
    order p (x ^ n) = (n : ℤ) * order p x := by
  rw [← zpow_natCast, zpow_order]
private lemma prime_exp (A : SArithmeticData F) (p : ExteriorPrime A) :
    idealPrimeExponent p.val.asIdeal (primeIdeal A p).val = 1 := by
  simp [primeIdeal, idealPrimeExponent, UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible]

theorem coefficient_arguments_units (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (v : Coordinates A G m D b) :
    (∀ p : ExteriorPrime A, p.val ∈ support D.d.val →
      order p.val (dArgument A G U m D b v p) = 0) ∧
    (∀ p : ExteriorPrime A, p.val ∈ support b.f.val →
      order p.val (fArgument A G U m D b v p) = 0) ∧
    (∀ p : ExteriorPrime A, p.val ∈ support v.c.val →
      order p.val (cArgument A G U m D b v p) = 0) := by
  have hdf (p : HeightOneSpectrum (𝓞 F)) (hp : p ∈ support D.d.val) : p ∉ support b.f.val := by
    intro hf
    exact disjoint_support _ _ D.h.property.1 D.d.property.1 D.coprime p (f_in_h A G m D b p hf) hp
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hf := hdf p.val hp
    have ha := exponent_zero _ _ (supported_a A G m D b v p.val hf)
    have hc := exponent_zero _ _ (coprime_parts A G m D b v p.val (Or.inl hp)).1
    have hn := exponent_zero _ _ (coprime_parts A G m D b v p.val (Or.inl hp)).2
    have hd := exponent_one _ D.d.property.1 D.squarefree p.val hp
    have hf' := exponent_zero _ _ hf
    simp only [dArgument, mul_order, div_order, zpow_order, pow_order, unit_order,
      generator_order, prime_exp, ha, hc, hn, hd, hf']
    ring
  · intro p hp
    have hd := disjoint_support _ _ D.h.property.1 D.d.property.1 D.coprime p.val (f_in_h A G m D b p.val hp)
    have hc := exponent_zero _ _ (coprime_parts A G m D b v p.val (Or.inr hp)).1
    have hn := exponent_zero _ _ (coprime_parts A G m D b v p.val (Or.inr hp)).2
    have hd' := exponent_zero _ _ hd
    have hf := exponent_one _ b.f.property.1 b.squarefree p.val hp
    simp only [fArgument, mul_order, div_order, zpow_order, pow_order, unit_order,
      generator_order, prime_exp, hc, hn, hd', hf]
    ring
  · intro p hp
    have hnot : p.val ∉ support D.d.val ∧ p.val ∉ support b.f.val := by
      constructor <;> intro h
      · exact (coprime_parts A G m D b v p.val (Or.inl h)).1 hp
      · exact (coprime_parts A G m D b v p.val (Or.inr h)).1 hp
    have ha := exponent_zero _ _ (supported_a A G m D b v p.val hnot.2)
    have hd := exponent_zero _ _ hnot.1
    have hf := exponent_zero _ _ hnot.2
    have hc := exponent_one _ v.c.property.1 v.c_squarefree p.val hp
    simp only [cArgument, mul_order, div_order, zpow_order, pow_order, unit_order,
      generator_order, prime_exp, ha, hd, hf, hc]
    ring

def exactCoefficient (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) : ℂ :=
  ((∏ p ∈ support D.h.val \ support b.f.val,
      (1 - (idealNorm p.asIdeal : ℂ)⁻¹)) /
    ((Real.sqrt (A.exteriorNorm v.c) : ℂ) * (A.exteriorNorm v.n : ℂ))) *
  (∏ p : {p // p ∈ support D.d.val},
    omegaScalar A σ ψ (supportPrime A D.d p) *
      symbol A σ (supportPrime A D.d p)
        (dArgument A G U m D b v (supportPrime A D.d p))) *
  (∏ p : {p // p ∈ support b.f.val},
    scalar A σ ψ (supportPrime A b.f p) (rowIndex A m p.val)
        (idealPrimeExponent p.val.asIdeal v.a.val) *
      symbol A σ (supportPrime A b.f p)
        (fArgument A G U m D b v (supportPrime A b.f p)) ^
          phaseExponent (rowIndex A m p.val) (idealPrimeExponent p.val.asIdeal v.a.val)) *
  (∏ p : {p // p ∈ support v.c.val},
    gaussTwo A σ ψ (supportPrime A v.c p) *
      symbol A σ (supportPrime A v.c p)
        (cArgument A G U m D b v (supportPrime A v.c p)) ^ 2)

def sphericalFactor (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (p : ExteriorPrime A) (x : Fˣ) : ℂ :=
  sexticSphericalCoefficient (residueCharacter A σ p) (ψ p) (order p.val x) *
    symbol A σ p (localUnit A G p x) ^ (2 * order p.val x)

def branchLocalFactor (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (p : ExteriorPrime A) (x : Fˣ) : ℂ :=
  if p.val ∈ support D.d.val ∪ support b.f.val then
    sexticReflectedNonzeroDigits (residueCharacter A σ p) (ψ p)
      (rowIndex A m p.val) (order p.val x + 2)
      (unitResidue p.val (localUnit A G p x))
  else if p.val ∈ support D.h.val then
    (1 - (idealNorm p.val.asIdeal : ℂ)⁻¹) * sphericalFactor A G σ ψ p x
  else sphericalFactor A G σ ψ p x

def branchCoefficient (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (x : Fˣ) : ℂ :=
  ∏ᶠ p : ExteriorPrime A, branchLocalFactor A G σ ψ m D b p x

namespace CanonicalCoefficientProof

private lemma ord_mul (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
    order p (x * y) = order p x + order p y := by
  simp only [order, Units.val_mul, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
    ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]

private lemma ord_zpow (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) (n : ℤ) :
    order p (x ^ n) = n * order p x := by
  simp only [order, Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow,
    smul_eq_mul]
  ring

private lemma ord_div (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
    order p (x / y) = order p x - order p y := by
  rw [div_eq_mul_inv, ord_mul, ← zpow_neg_one, ord_zpow]; ring

private lemma ord_pow (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) (n : ℕ) :
    order p (x ^ n) = (n : ℤ) * order p x := by
  rw [← zpow_natCast, ord_zpow]

private lemma exponent_zero_aux (I : Ideal (𝓞 F)) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∉ support I) : idealPrimeExponent p.asIdeal I = 0 := by
  apply Multiset.count_eq_zero.mpr
  simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hp

private lemma exponent_one_aux (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hs : Squarefree I)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∈ support I) : idealPrimeExponent p.asIdeal I = 1 := by
  apply Multiset.count_eq_one_of_mem
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI |>.mp hs)
  simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hp

private lemma mem_support_iff_aux (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (p : HeightOneSpectrum (𝓞 F)) : p ∈ support I ↔ I ≤ p.asIdeal := by
  simp only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset]
  exact Ideal.mem_normalizedFactors_iff hI |>.trans (and_iff_right p.isPrime)

private lemma support_divides_aux (I J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) (h : I ∣ J)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∈ support I) : p ∈ support J := by
  have hI : I ≠ ⊥ := by
    intro hi
    obtain ⟨K, hK⟩ := h
    exact hJ (by simpa [hi] using hK)
  exact (mem_support_iff_aux J hJ p).mpr
    ((Ideal.dvd_iff_le.mp h).trans ((mem_support_iff_aux I hI p).mp hp))

private lemma support_radical_aux (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (p : HeightOneSpectrum (𝓞 F)) : p ∈ support (idealRadical I) ↔ p ∈ support I := by
  simp only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset]
  rw [← Multiset.count_ne_zero, ← Multiset.count_ne_zero]
  change idealPrimeExponent p.asIdeal (idealRadical I) ≠ 0 ↔
    idealPrimeExponent p.asIdeal I ≠ 0
  rw [idealPrimeExponent_radical I hI _ p.prime]
  by_cases hp : p.asIdeal ∈ idealPrimeSupport I
  · simp only [if_pos hp]
    constructor
    · intro _
      exact Multiset.count_ne_zero.mpr
        (by simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hp)
    · intro _; norm_num
  · simp only [if_neg hp, ne_eq, not_true_eq_false, false_iff, not_not]
    exact Multiset.count_eq_zero.mpr
      (by simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hp)

private lemma disjoint_support_aux (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : I ⊔ J = ⊤) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∈ support I) : p ∉ support J := by
  intro hq
  have ht : (⊤ : Ideal (𝓞 F)) ≤ p.asIdeal := by
    rw [← hcop]
    exact sup_le ((mem_support_iff_aux I hI p).mp hp) ((mem_support_iff_aux J hJ p).mp hq)
  exact p.isPrime.ne_top (top_le_iff.mp ht)

private lemma unit_ord_aux (A : SArithmeticData F) (p : ExteriorPrime A) (u : A.U) :
    order p.val u.val = 0 := by
  simp [order, u.property p.val p.property]

private lemma f_in_h_aux (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∈ support b.f.val) : p ∈ support D.h.val :=
  (support_radical_aux _ D.h.property.1 p).mp
    (support_divides_aux _ _ (idealRadical_squarefree_nonzero _ D.h.property.1).2
      b.divides_radical p hp)

private lemma supported_a_aux (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∉ support b.f.val) : p ∉ support v.a.val := by
  intro ha
  exact hp (by
    simpa only [support, Finset.mem_preimage] using
      v.a_supported (show p.asIdeal ∈ idealPrimeSupport v.a.val by
        simpa only [support, Finset.mem_preimage] using ha))

private lemma coprime_parts_aux (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) (p : HeightOneSpectrum (𝓞 F)) :
    (p ∈ support D.d.val ∨ p ∈ support b.f.val) →
      p ∉ support v.c.val ∧ p ∉ support v.n.val := by
  intro hp
  have hd : D.d.val * b.f.val ≤ p.asIdeal := by
    rcases hp with hp | hp
    · exact Ideal.mul_le_left.trans ((mem_support_iff_aux _ D.d.property.1 p).mp hp)
    · exact Ideal.mul_le_right.trans ((mem_support_iff_aux _ b.f.property.1 p).mp hp)
  have hcn : v.c.val * v.n.val ⊔ D.d.val * b.f.val = ⊤ := v.coprime
  constructor <;> intro h
  · have ht : (⊤ : Ideal (𝓞 F)) ≤ p.asIdeal := by
      rw [← hcn]
      exact sup_le (Ideal.mul_le_left.trans
        ((mem_support_iff_aux _ v.c.property.1 p).mp h)) hd
    exact p.isPrime.ne_top (top_le_iff.mp ht)
  · have ht : (⊤ : Ideal (𝓞 F)) ≤ p.asIdeal := by
      rw [← hcn]
      exact sup_le (Ideal.mul_le_right.trans
        ((mem_support_iff_aux _ v.n.property.1 p).mp h)) hd
    exact p.isPrime.ne_top (top_le_iff.mp ht)

private lemma not_mem_d_of_mem_f (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∈ support b.f.val) : p ∉ support D.d.val :=
  disjoint_support_aux _ _ D.h.property.1 D.d.property.1 D.coprime
    p (f_in_h_aux A G m D b p hp)

private lemma not_mem_f_of_mem_d (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∈ support D.d.val) : p ∉ support b.f.val := fun hf =>
  disjoint_support_aux _ _ D.h.property.1 D.d.property.1 D.coprime p
    (f_in_h_aux A G m D b p hf) hp

private theorem order_coordinateRepresentative_of_mem_d (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hp : p.val ∈ support D.d.val) :
    order p.val (coordinateRepresentative A G U m D b v) = -2 := by
  have hf : p.val ∉ support b.f.val := not_mem_f_of_mem_d A G m D b p.val hp
  have ha : p.val ∉ support v.a.val := supported_a_aux A G m D b v p.val hf
  have hc : p.val ∉ support v.c.val :=
    (coprime_parts_aux A G m D b v p.val (Or.inl hp)).1
  have hn : p.val ∉ support v.n.val :=
    (coprime_parts_aux A G m D b v p.val (Or.inl hp)).2
  simp only [coordinateRepresentative, ord_div, ord_mul, ord_zpow, ord_pow,
    unit_ord_aux, generator_order, exponent_zero_aux _ _ ha, exponent_zero_aux _ _ hc,
    exponent_zero_aux _ _ hn, exponent_one_aux _ D.d.property.1 D.squarefree p.val hp,
    exponent_zero_aux _ _ hf]
  ring

private theorem order_coordinateRepresentative_of_mem_f (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hp : p.val ∈ support b.f.val) :
    order p.val (coordinateRepresentative A G U m D b v) + 2 =
      idealPrimeExponent p.val.asIdeal v.a.val := by
  have hd : p.val ∉ support D.d.val := not_mem_d_of_mem_f A G m D b p.val hp
  have hc : p.val ∉ support v.c.val :=
    (coprime_parts_aux A G m D b v p.val (Or.inr hp)).1
  have hn : p.val ∉ support v.n.val :=
    (coprime_parts_aux A G m D b v p.val (Or.inr hp)).2
  simp only [coordinateRepresentative, ord_div, ord_mul, ord_zpow, ord_pow,
    unit_ord_aux, generator_order, exponent_zero_aux _ _ hd, exponent_zero_aux _ _ hc,
    exponent_zero_aux _ _ hn, exponent_one_aux _ b.f.property.1 b.squarefree p.val hp]
  ring

private theorem order_coordinateRepresentative_of_not_mem (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hd : p.val ∉ support D.d.val) (hf : p.val ∉ support b.f.val) :
    order p.val (coordinateRepresentative A G U m D b v) =
      idealPrimeExponent p.val.asIdeal v.c.val +
        3 * idealPrimeExponent p.val.asIdeal v.n.val := by
  have ha : p.val ∉ support v.a.val := supported_a_aux A G m D b v p.val hf
  simp only [coordinateRepresentative, ord_div, ord_mul, ord_zpow, ord_pow,
    unit_ord_aux, generator_order, exponent_zero_aux _ _ ha, exponent_zero_aux _ _ hd,
    exponent_zero_aux _ _ hf]
  ring

private theorem localUnit_coordinateRepresentative_of_mem_d (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hp : p.val ∈ support D.d.val) :
    localUnit A G p (coordinateRepresentative A G U m D b v) =
      dArgument A G U m D b v p := by
  rw [localUnit, order_coordinateRepresentative_of_mem_d A G U m D b v p hp]
  simp only [coordinateRepresentative, dArgument]
  simp only [zpow_sub, zpow_add, zpow_neg, zpow_ofNat, zpow_natCast,
    div_pow, mul_pow, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_pow]
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_zpow_eq_zpow_val, zpow_natCast, pow_one, ← Nat.cast_mul, ← pow_mul]
  field_simp
  <;> ring

private theorem localUnit_coordinateRepresentative_of_mem_f (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hp : p.val ∈ support b.f.val) :
    localUnit A G p (coordinateRepresentative A G U m D b v) =
      fArgument A G U m D b v p := by
  have ho := order_coordinateRepresentative_of_mem_f A G U m D b v p hp
  have ho' : order p.val (coordinateRepresentative A G U m D b v) =
      (idealPrimeExponent p.val.asIdeal v.a.val : ℤ) - 2 := by omega
  rw [localUnit, ho']
  simp only [coordinateRepresentative, fArgument]
  simp only [zpow_sub, zpow_add, zpow_neg, zpow_ofNat, zpow_natCast,
    div_pow, mul_pow, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_pow]
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_zpow_eq_zpow_val, zpow_natCast, pow_one, ← Nat.cast_mul, ← pow_mul]
  field_simp
  <;> ring

private theorem localUnit_coordinateRepresentative_of_mem_c (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hp : p.val ∈ support v.c.val) :
    localUnit A G p (coordinateRepresentative A G U m D b v) =
      cArgument A G U m D b v p * localUnit A G p (G.generator v.n) ^ 3 := by
  have hd : p.val ∉ support D.d.val := fun h =>
    (coprime_parts_aux A G m D b v p.val (Or.inl h)).1 hp
  have hf : p.val ∉ support b.f.val := fun h =>
    (coprime_parts_aux A G m D b v p.val (Or.inr h)).1 hp
  rw [localUnit, order_coordinateRepresentative_of_not_mem A G U m D b v p hd hf,
    exponent_one_aux _ v.c.property.1 v.c_squarefree p.val hp]
  simp only [coordinateRepresentative, cArgument, localUnit, generator_order, Nat.cast_one]
  simp only [zpow_sub, zpow_add, zpow_neg, zpow_ofNat, zpow_natCast,
    div_pow, mul_pow, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_pow]
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_zpow_eq_zpow_val, zpow_natCast, pow_one, ← Nat.cast_mul, ← pow_mul]
  field_simp
  ring_nf
  change (_ : F) ^ (idealPrimeExponent p.val.asIdeal v.n.val * 3) =
    (_ : F) ^ ((idealPrimeExponent p.val.asIdeal v.n.val : ℤ) * 3)
  have he : (idealPrimeExponent p.val.asIdeal v.n.val : ℤ) * 3 =
      ((idealPrimeExponent p.val.asIdeal v.n.val * 3 : ℕ) : ℤ) := by push_cast; rfl
  rw [he, zpow_natCast]

private lemma residue_character_order (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) : orderOf (residueCharacter A σ p) = 6 := by
  apply DHCubic.orderOf_normalizedSextic_complex F A p.val p.property σ
  exact (DHCubic.existsUnique_normalizedSextic F A p.val p.property).exists.choose_spec

private lemma character_six {k : Type*} [Field k] (χ : MulChar k ℂ)
    (hχ : orderOf χ = 6) (u : k) (hu : u ≠ 0) : χ u ^ 6 = 1 := by
  have h := congrArg (fun c : MulChar k ℂ => c u) (pow_orderOf_eq_one χ)
  simpa [hχ, MulChar.pow_apply' χ (by norm_num : (6 : ℕ) ≠ 0),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hu)] using h

private lemma reduction_spec_aux (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ)
    (hx : order p x = 0) : IsUnitResidue p x (unitResidue p x) := by
  simpa only [unitResidue, dif_pos hx] using (existsUnique_unitResidue p x hx).exists.choose_spec

private lemma reduction_mul_aux (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ)
    (hx : order p x = 0) (hy : order p y = 0) :
    unitResidue p (x * y) = unitResidue p x * unitResidue p y := by
  have hxy : order p (x * y) = 0 := by rw [ord_mul, hx, hy, add_zero]
  apply (existsUnique_unitResidue p (x * y) hxy).unique (reduction_spec_aux p (x * y) hxy)
  obtain ⟨a, b, ha, hb, hx', hrx⟩ := reduction_spec_aux p x hx
  obtain ⟨c, d, hc, hd, hy', hry⟩ := reduction_spec_aux p y hy
  refine ⟨a * c, b * d, ?_, ?_, ?_, ?_⟩
  · exact fun h => (p.isPrime.mem_or_mem h).elim ha hc
  · exact fun h => (p.isPrime.mem_or_mem h).elim hb hd
  · simp only [Units.val_mul, hx', hy', map_mul, mul_div_mul_comm]
  · rw [hrx, hry, map_mul, map_mul, mul_div_mul_comm]

private lemma reduction_one_aux (p : HeightOneSpectrum (𝓞 F)) :
    unitResidue p (1 : Fˣ) = 1 := by
  have h1 : order p (1 : Fˣ) = 0 := by simp [order]
  apply (existsUnique_unitResidue p 1 h1).unique (reduction_spec_aux p 1 h1)
  refine ⟨1, 1, p.isPrime.one_notMem, p.isPrime.one_notMem, ?_, ?_⟩ <;> simp

private lemma reduction_pow_aux (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ)
    (hx : order p x = 0) (n : ℕ) : unitResidue p (x ^ n) = unitResidue p x ^ n := by
  have hp (n : ℕ) : order p (x ^ n) = 0 := by rw [ord_pow, hx, mul_zero]
  induction n with
  | zero => simp [reduction_one_aux]
  | succ n ih => rw [pow_succ, reduction_mul_aux p _ _ (hp n) hx, ih, pow_succ]

private theorem symbol_mul_cube_sq (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x y : Fˣ) (hx : order p.val x = 0)
    (hy : order p.val y = 0) :
    symbol A σ p (x * y ^ 3) ^ 2 = symbol A σ p x ^ 2 := by
  have hy3 : order p.val (y ^ 3) = 0 := by rw [ord_pow, hy, mul_zero]
  simp only [symbol, reduction_mul_aux _ _ _ hx hy3, reduction_pow_aux _ _ hy,
    map_mul, map_pow, mul_pow, ← pow_mul]
  rw [show 3 * 2 = 6 by norm_num,
    character_six _ (residue_character_order A σ p) _ (unitResidue_ne_zero _ _ hy), mul_one]

private theorem symbol_localUnit_coordinateRepresentative_of_mem_c (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hp : p.val ∈ support v.c.val) :
    symbol A σ p (localUnit A G p (coordinateRepresentative A G U m D b v)) ^ 2 =
      symbol A σ p (cArgument A G U m D b v p) ^ 2 := by
  rw [localUnit_coordinateRepresentative_of_mem_c A G U m D b v p hp]
  exact symbol_mul_cube_sq A σ p _ _
    ((coefficient_arguments_units A G U m D b v).2.2 p hp) (localUnit_order A G p _)

private lemma residue_card_coprime (A : SArithmeticData F) (p : ExteriorPrime A) :
    Nat.Coprime (Fintype.card (DHCubic.Residue F p.val)) 6 := by
  have hm := A.exterior_norm_mod_twelve p.val p.property
  have hc : Fintype.card (DHCubic.Residue F p.val) = Ideal.absNorm p.val.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [← hc] at hm
  have hm6 : Fintype.card (DHCubic.Residue F p.val) % 6 = 1 := by omega
  rw [← ZMod.coprime_mod_iff_coprime, hm6]
  exact Nat.coprime_one_left 6

private theorem nonzeroDigits_eq_scalar_phase (A : SArithmeticData F) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (p : ExteriorPrime A) (hψ : (ψ p).IsPrimitive) (j : Fin 6) (e : ℕ)
    (t : DHCubic.Residue F p.val) (ht : t ≠ 0) :
    sexticReflectedNonzeroDigits (residueCharacter A σ p) (ψ p) j (e : ℤ) t =
      scalar A σ ψ p j e * residueCharacter A σ p t ^ phaseExponent j e := by
  have hχ := residue_character_order A σ p
  have hQ := residue_card_coprime A p
  have h6 := character_six _ hχ t ht
  by_cases he : e = 0
  · subst e
    simp only [Nat.cast_zero]
    rw [sexticReflectedNonzeroDigits_depth_zero _ _ hχ hψ hQ j t ht]
    have hs : scalar A σ ψ p j 0 =
        sexticReflectedDepthZeroScalar (residueCharacter A σ p) (ψ p) j := by
      simp only [scalar, Nat.cast_zero]
      rw [sexticReflectedNonzeroDigits_depth_zero _ _ hχ hψ hQ j 1 one_ne_zero]
      simp
    rw [hs]
    simp only [phaseExponent, ite_true]
    rw [← pow_eq_pow_mod _ h6]
  · have hepos : (0 : ℤ) < e := by exact_mod_cast Nat.pos_of_ne_zero he
    by_cases hj : j = 4
    · subst j
      rw [sexticReflectedNonzeroDigits_positive _ _ hχ hψ hQ _ hepos t ht]
      have hs : scalar A σ ψ p 4 e =
          sexticSphericalCoefficient (residueCharacter A σ p) (ψ p) e *
            ((Fintype.card (DHCubic.Residue F p.val) : ℂ) - 1) /
              sexticMaskGaussSum (residueCharacter A σ p) (ψ p) 4 := by
        simp only [scalar]
        rw [sexticReflectedNonzeroDigits_positive _ _ hχ hψ hQ _ hepos 1 one_ne_zero]
        simp
      rw [hs]
      have hc : (4 : ℤ) + 2 * (e : ℤ) = ((4 + 2 * e : ℕ) : ℤ) := by push_cast; rfl
      rw [hc, zpow_natCast]
      simp only [phaseExponent, if_neg he]
      rw [← pow_eq_pow_mod _ h6]
      ring
    · have hj' : j.val ≠ 4 := by intro h; apply hj; exact Fin.ext h
      rw [sexticReflectedNonzeroDigits_eq_zero _ _ hχ hψ hQ j _ t ht
        (Or.inr (Or.inr ⟨hepos, hj'⟩))]
      have hs : scalar A σ ψ p j e = 0 := by
        exact sexticReflectedNonzeroDigits_eq_zero _ _ hχ hψ hQ j _ 1 one_ne_zero
          (Or.inr (Or.inr ⟨hepos, hj'⟩))
      rw [hs, zero_mul]

private theorem branchLocalFactor_coordinateRepresentative_of_mem_f (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hp : p.val ∈ support b.f.val) (hψ : (ψ p).IsPrimitive) :
    branchLocalFactor A G σ ψ m D b p (coordinateRepresentative A G U m D b v) =
      scalar A σ ψ p (rowIndex A m p.val) (idealPrimeExponent p.val.asIdeal v.a.val) *
        symbol A σ p (fArgument A G U m D b v p) ^
          phaseExponent (rowIndex A m p.val) (idealPrimeExponent p.val.asIdeal v.a.val) := by
  simp only [branchLocalFactor, Finset.mem_union, hp, or_true, if_true]
  rw [order_coordinateRepresentative_of_mem_f A G U m D b v p hp,
    localUnit_coordinateRepresentative_of_mem_f A G U m D b v p hp]
  exact nonzeroDigits_eq_scalar_phase A σ ψ p hψ _ _ _
    (unitResidue_ne_zero _ _ ((coefficient_arguments_units A G U m D b v).2.1 p hp))

private lemma rowIndex_d_aux (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (p : ExteriorPrime A) (hp : p.val ∈ support D.d.val) : rowIndex A m p.val = 1 := by
  have hh := exponent_zero_aux _ _ (disjoint_support_aux _ _ D.d.property.1 D.h.property.1
    (by rw [sup_comm]; exact D.coprime) p.val hp)
  have hd := exponent_one_aux _ D.d.property.1 D.squarefree p.val hp
  have hr : order p.val (ThetaReflectionData.rowUnit A m) = 1 := by
    rw [D.row_eq, ord_mul, unit_ord_aux, generator_order, D.factorization]
    simp only [idealPrimeExponent,
      UniqueFactorizationMonoid.normalizedFactors_mul D.h.property.1 D.d.property.1,
      Multiset.count_add] at *
    rw [hh, hd]; norm_num
  apply Fin.ext
  simp [rowIndex, hr]

private theorem branchLocalFactor_coordinateRepresentative_of_mem_d (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hp : p.val ∈ support D.d.val) (hψ : (ψ p).IsPrimitive) :
    branchLocalFactor A G σ ψ m D b p (coordinateRepresentative A G U m D b v) =
      omegaScalar A σ ψ p * symbol A σ p (dArgument A G U m D b v p) := by
  simp only [branchLocalFactor, Finset.mem_union, hp, true_or, if_true]
  rw [order_coordinateRepresentative_of_mem_d A G U m D b v p hp,
    localUnit_coordinateRepresentative_of_mem_d A G U m D b v p hp,
    rowIndex_d_aux A G m D p hp]
  norm_num only
  have he := nonzeroDigits_eq_scalar_phase A σ ψ p hψ 1 0 _
    (unitResidue_ne_zero _ _ ((coefficient_arguments_units A G U m D b v).1 p hp))
  simpa [omegaScalar, phaseExponent, symbol] using he

private theorem symbol_localUnit_pow_three (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (p : ExteriorPrime A) (x : Fˣ) (k : ℕ) :
    symbol A σ p (localUnit A G p x) ^ (2 * (3 * (k : ℤ))) = 1 := by
  have h6 := character_six _ (residue_character_order A σ p) _
    (unitResidue_ne_zero _ _ (localUnit_order A G p x))
  have he : 2 * (3 * (k : ℤ)) = ((6 * k : ℕ) : ℤ) := by push_cast; ring
  rw [he, zpow_natCast, pow_mul, symbol, h6, one_pow]

private theorem sphericalFactor_coordinateRepresentative_of_not_mem_c (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hd : p.val ∉ support D.d.val) (hf : p.val ∉ support b.f.val)
    (hc : p.val ∉ support v.c.val) :
    sphericalFactor A G σ ψ p (coordinateRepresentative A G U m D b v) =
      (idealNorm p.val.asIdeal : ℂ) ^ (-(idealPrimeExponent p.val.asIdeal v.n.val : ℤ)) := by
  have ho := order_coordinateRepresentative_of_not_mem A G U m D b v p hd hf
  rw [exponent_zero_aux _ _ hc, Nat.cast_zero, zero_add] at ho
  have hcard : Fintype.card (DHCubic.Residue F p.val) = idealNorm p.val.asIdeal := by
    simp only [idealNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hcardC : (Fintype.card (DHCubic.Residue F p.val) : ℂ) =
      (idealNorm p.val.asIdeal : ℂ) := by exact_mod_cast hcard
  rw [sphericalFactor, ho, symbol_localUnit_pow_three]
  simp only [sexticSphericalCoefficient, hcardC, mul_one]
  have hn : (0 : ℤ) ≤ idealPrimeExponent p.val.asIdeal v.n.val := by positivity
  rw [if_neg (by omega), show (3 * (idealPrimeExponent p.val.asIdeal v.n.val : ℤ)) % 3 = 0 by omega,
    if_pos rfl]
  congr 1
  rw [Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]

private theorem coordinateFrequency_supported (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D) (v : Coordinates A G m D b) :
    Supported A G m D b (coordinateFrequency A G U m D b v) := by
  refine ⟨coordinateRepresentative A G U m D b v, rfl, ?_, ?_, ?_⟩
  · intro p hp
    exact order_coordinateRepresentative_of_mem_d A G U m D b v
      ⟨p, support_outside A D.d p hp⟩ hp
  · intro p hp
    rw [order_coordinateRepresentative_of_mem_f A G U m D b v
      ⟨p, support_outside A b.f p hp⟩ hp]
    constructor
    · positivity
    · rcases v.a_exponents p hp with he | he
      · left; exact_mod_cast he
      · right; exact_mod_cast he
  · intro p hd hf
    rw [order_coordinateRepresentative_of_not_mem A G U m D b v p hd hf]
    have hc : idealPrimeExponent p.val.asIdeal v.c.val = 0 ∨
        idealPrimeExponent p.val.asIdeal v.c.val = 1 := by
      by_cases h : p.val ∈ support v.c.val
      · exact Or.inr (exponent_one_aux _ v.c.property.1 v.c_squarefree p.val h)
      · exact Or.inl (exponent_zero_aux _ _ h)
    constructor
    · positivity
    · rcases hc with hc | hc <;> rw [hc] <;> omega

private theorem symbol_localUnit_pow_three_add_one (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (p : ExteriorPrime A) (x : Fˣ) (k : ℕ) :
    symbol A σ p (localUnit A G p x) ^ (2 * (1 + 3 * (k : ℤ))) =
      symbol A σ p (localUnit A G p x) ^ 2 := by
  have h6 := character_six _ (residue_character_order A σ p) _
    (unitResidue_ne_zero _ _ (localUnit_order A G p x))
  have he : 2 * (1 + 3 * (k : ℤ)) = ((2 + 6 * k : ℕ) : ℤ) := by push_cast; ring
  rw [he, zpow_natCast, pow_add, pow_mul, symbol, h6, one_pow, mul_one]

private theorem sphericalFactor_coordinateRepresentative_of_mem_c (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hp : p.val ∈ support v.c.val) :
    sphericalFactor A G σ ψ p (coordinateRepresentative A G U m D b v) =
      (idealNorm p.val.asIdeal : ℂ) ^ (-(idealPrimeExponent p.val.asIdeal v.n.val : ℤ)) *
        (Real.sqrt (idealNorm p.val.asIdeal) : ℂ)⁻¹ * gaussTwo A σ ψ p *
          symbol A σ p (cArgument A G U m D b v p) ^ 2 := by
  have hd : p.val ∉ support D.d.val := fun h =>
    (coprime_parts_aux A G m D b v p.val (Or.inl h)).1 hp
  have hf : p.val ∉ support b.f.val := fun h =>
    (coprime_parts_aux A G m D b v p.val (Or.inr h)).1 hp
  have ho := order_coordinateRepresentative_of_not_mem A G U m D b v p hd hf
  rw [exponent_one_aux _ v.c.property.1 v.c_squarefree p.val hp, Nat.cast_one] at ho
  rw [sphericalFactor, ho, symbol_localUnit_pow_three_add_one,
    symbol_localUnit_coordinateRepresentative_of_mem_c A G U σ m D b v p hp]
  have hn : (0 : ℤ) ≤ idealPrimeExponent p.val.asIdeal v.n.val := by positivity
  have he : (1 + 3 * (idealPrimeExponent p.val.asIdeal v.n.val : ℤ)) / 3 =
      idealPrimeExponent p.val.asIdeal v.n.val := by omega
  simp only [sexticSphericalCoefficient, gaussTwo]
  rw [if_neg (by omega),
    show (1 + 3 * (idealPrimeExponent p.val.asIdeal v.n.val : ℤ)) % 3 = 1 by omega,
    if_neg (by norm_num : (1 : ℤ) ≠ 0), if_pos rfl, he]
  have hcard : (Fintype.card (DHCubic.Residue F p.val) : ℝ) = idealNorm p.val.asIdeal := by
    simp only [idealNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hcardC : (Fintype.card (DHCubic.Residue F p.val) : ℂ) =
      (idealNorm p.val.asIdeal : ℂ) := by exact_mod_cast hcard
  rw [hcard, hcardC]

private theorem branchLocalFactor_coordinateRepresentative_of_not_mem (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hd : p.val ∉ support D.d.val) (hf : p.val ∉ support b.f.val) :
    branchLocalFactor A G σ ψ m D b p (coordinateRepresentative A G U m D b v) =
      (if p.val ∈ support D.h.val then (1 - (idealNorm p.val.asIdeal : ℂ)⁻¹) else 1) *
        sphericalFactor A G σ ψ p (coordinateRepresentative A G U m D b v) := by
  simp only [branchLocalFactor, Finset.mem_union, hd, hf, or_self, if_false]
  split_ifs <;> simp

private theorem branchLocalFactor_coordinateRepresentative_exact (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hψ : (ψ p).IsPrimitive) :
    branchLocalFactor A G σ ψ m D b p (coordinateRepresentative A G U m D b v) =
      if p.val ∈ support D.d.val then
        omegaScalar A σ ψ p * symbol A σ p (dArgument A G U m D b v p)
      else if p.val ∈ support b.f.val then
        scalar A σ ψ p (rowIndex A m p.val) (idealPrimeExponent p.val.asIdeal v.a.val) *
          symbol A σ p (fArgument A G U m D b v p) ^
            phaseExponent (rowIndex A m p.val) (idealPrimeExponent p.val.asIdeal v.a.val)
      else
        (if p.val ∈ support D.h.val then 1 - (idealNorm p.val.asIdeal : ℂ)⁻¹ else 1) *
          (idealNorm p.val.asIdeal : ℂ) ^ (-(idealPrimeExponent p.val.asIdeal v.n.val : ℤ)) *
            (if p.val ∈ support v.c.val then
              (Real.sqrt (idealNorm p.val.asIdeal) : ℂ)⁻¹ * gaussTwo A σ ψ p *
                symbol A σ p (cArgument A G U m D b v p) ^ 2 else 1) := by
  by_cases hd : p.val ∈ support D.d.val
  · rw [if_pos hd]
    exact branchLocalFactor_coordinateRepresentative_of_mem_d A G U σ ψ m D b v p hd hψ
  · rw [if_neg hd]
    by_cases hf : p.val ∈ support b.f.val
    · rw [if_pos hf]
      exact branchLocalFactor_coordinateRepresentative_of_mem_f A G U σ ψ m D b v p hf hψ
    · rw [if_neg hf, branchLocalFactor_coordinateRepresentative_of_not_mem A G U σ ψ m D b v p hd hf]
      by_cases hc : p.val ∈ support v.c.val
      · rw [if_pos hc, sphericalFactor_coordinateRepresentative_of_mem_c A G U σ ψ m D b v p hc]
        ring
      · rw [if_neg hc, sphericalFactor_coordinateRepresentative_of_not_mem_c A G U σ ψ m D b v p hd hf hc,
          mul_one]

private theorem branchCoefficient_coordinateRepresentative_eq_prod (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) (s : Finset (ExteriorPrime A))
    (hs : ∀ p : ExteriorPrime A,
      p.val ∈ support D.d.val ∪ support b.f.val ∪ support D.h.val ∪
        support v.c.val ∪ support v.n.val → p ∈ s) :
    branchCoefficient A G σ ψ m D b (coordinateRepresentative A G U m D b v) =
      ∏ p ∈ s, branchLocalFactor A G σ ψ m D b p (coordinateRepresentative A G U m D b v) := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro p hp
  by_contra hnots
  have h : p.val ∉ support D.d.val ∪ support b.f.val ∪ support D.h.val ∪
      support v.c.val ∪ support v.n.val := fun h => hnots (hs p h)
  simp only [Finset.mem_union, not_or] at h
  have hsph := sphericalFactor_coordinateRepresentative_of_not_mem_c A G U σ ψ m D b v p
    h.1.1.1.1 h.1.1.1.2 h.1.2
  rw [exponent_zero_aux _ _ h.2, Nat.cast_zero, neg_zero, zpow_zero] at hsph
  apply hp
  change branchLocalFactor A G σ ψ m D b p (coordinateRepresentative A G U m D b v) = 1
  rw [branchLocalFactor_coordinateRepresentative_of_not_mem A G U σ ψ m D b v p h.1.1.1.1 h.1.1.1.2,
    if_neg h.1.1.2, hsph, mul_one]

lemma ideal_factorization (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    I = ∏ p ∈ idealPrimeSupport I, p ^ idealPrimeExponent p I := by
  unfold idealPrimeSupport idealPrimeExponent
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI).symm

lemma support_prod (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    {M : Type*} [CommMonoid M] (f : Ideal (𝓞 F) → M) :
    (∏ p ∈ support I, f p.asIdeal) = ∏ p ∈ idealPrimeSupport I, f p := by
  apply Finset.prod_bij (fun p _ => p.asIdeal)
  · intro p hp; simpa only [support, Finset.mem_preimage] using hp
  · intro p hp q hq he; exact HeightOneSpectrum.asIdeal_injective he
  · intro p hp
    have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor p
      (Multiset.mem_toFinset.mp hp)
    refine ⟨⟨p, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩, ?_, rfl⟩
    simpa only [support, Finset.mem_preimage] using hp
  · intro p hp; rfl

private lemma norm_prod (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (idealNorm I : ℂ) = ∏ p ∈ support I, (idealNorm p.asIdeal : ℂ) ^ idealPrimeExponent p.asIdeal I := by
  rw [support_prod I hI (fun p => (idealNorm p : ℂ) ^ idealPrimeExponent p I)]
  conv_lhs => rw [ideal_factorization I hI]
  simp only [idealNorm, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow, Complex.ofReal_prod,
    Complex.ofReal_pow, Complex.ofReal_natCast]

private lemma sqrt_norm_prod (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hs : Squarefree I) :
    (Real.sqrt (idealNorm I) : ℂ) = ∏ p ∈ support I, (Real.sqrt (idealNorm p.asIdeal) : ℂ) := by
  have hn : idealNorm I = ∏ p ∈ support I, idealNorm p.asIdeal := by
    apply Complex.ofReal_injective
    rw [norm_prod I hI, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have he : idealPrimeExponent p.asIdeal I = 1 := by
      apply Multiset.count_eq_one_of_mem
        (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI |>.mp hs)
      simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hp
    simp [he]
  rw [hn, Real.sqrt_prod (support I) (fun p hp => (idealNorm_ge_one p.asIdeal p.ne_bot).trans' (by norm_num)),
    Complex.ofReal_prod]

def extSupport (A : SArithmeticData F) (I : A.Exterior) : Finset (ExteriorPrime A) :=
  (support I.val).attach.map ⟨supportPrime A I, by
    intro p q h; exact Subtype.ext (congrArg (fun z : ExteriorPrime A => z.val) h)⟩

lemma mem_extSupport (A : SArithmeticData F) (I : A.Exterior) (p : ExteriorPrime A) :
    p ∈ extSupport A I ↔ p.val ∈ support I.val := by
  simp only [extSupport, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨q, rfl⟩; exact q.property
  · intro h; exact ⟨⟨p.val, h⟩, Subtype.ext rfl⟩

private lemma ext_prod (A : SArithmeticData F) (I : A.Exterior)
    {M : Type*} [CommMonoid M] (f : ExteriorPrime A → M) :
    (∏ p ∈ extSupport A I, f p) = ∏ p : {p // p ∈ support I.val}, f (supportPrime A I p) := by
  simp only [extSupport, Finset.prod_map, ← Finset.prod_attach (support I.val)]
  rfl

lemma ext_prod_val (A : SArithmeticData F) (I : A.Exterior)
    {M : Type*} [CommMonoid M] (f : HeightOneSpectrum (𝓞 F) → M) :
    (∏ p ∈ extSupport A I, f p.val) = ∏ p ∈ support I.val, f p := by
  rw [ext_prod]
  exact (Finset.prod_attach _ _)

private lemma extend_prod {α M : Type*} [DecidableEq α] [CommMonoid M]
    (s t : Finset α) (h : t ⊆ s) (f : α → M) :
    (∏ p ∈ s, if p ∈ t then f p else 1) = ∏ p ∈ t, f p := by
  rw [← Finset.prod_filter]
  congr 1
  exact Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr h)

private lemma mem_support_le (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (p : HeightOneSpectrum (𝓞 F)) : p ∈ support I ↔ I ≤ p.asIdeal := by
  simp only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset]
  exact Ideal.mem_normalizedFactors_iff hI |>.trans (and_iff_right p.isPrime)

private lemma df_disjoint (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) (b : Branch A G m D)
    (p : ExteriorPrime A) (hd : p.val ∈ support D.d.val) :
    p.val ∉ support D.h.val ∧ p.val ∉ support b.f.val := by
  have hh : p.val ∉ support D.h.val := by
    intro hp
    apply p.val.isPrime.ne_top
    apply top_le_iff.mp
    rw [← D.coprime]
    exact sup_le ((mem_support_le _ D.h.property.1 _).mp hp)
      ((mem_support_le _ D.d.property.1 _).mp hd)
  refine ⟨hh, ?_⟩
  intro hf
  have hrad : idealRadical D.h.val ≤ p.val.asIdeal :=
    (Ideal.dvd_iff_le.mp b.divides_radical).trans
      ((mem_support_le _ b.f.property.1 _).mp hf)
  apply hh
  apply (mem_support_le _ D.h.property.1 _).mpr
  have hdvd : idealRadical D.h.val ∣ D.h.val := by
    have hd := Multiset.toFinset_prod_dvd_prod (UniqueFactorizationMonoid.normalizedFactors D.h.val)
    have he := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors D.h.property.1)
    rw [he] at hd
    simpa only [idealRadical, idealPrimeSupport, id_eq] using hd
  exact (Ideal.dvd_iff_le.mp hdvd).trans hrad

private lemma cn_disjoint (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) (b : Branch A G m D)
    (v : Coordinates A G m D b) (p : ExteriorPrime A)
    (hdf : p.val ∈ support D.d.val ∨ p.val ∈ support b.f.val) :
    p.val ∉ support v.c.val ∧ p.val ∉ support v.n.val := by
  have hdfle : D.d.val * b.f.val ≤ p.val.asIdeal := by
    rcases hdf with hd | hf
    · exact Ideal.mul_le_left.trans ((mem_support_le _ D.d.property.1 _).mp hd)
    · exact Ideal.mul_le_right.trans ((mem_support_le _ b.f.property.1 _).mp hf)
  constructor <;> intro hp
  · apply p.val.isPrime.ne_top
    apply top_le_iff.mp
    rw [← v.coprime]
    exact sup_le (Ideal.mul_le_left.trans ((mem_support_le _ v.c.property.1 _).mp hp)) hdfle
  · apply p.val.isPrime.ne_top
    apply top_le_iff.mp
    rw [← v.coprime]
    exact sup_le (Ideal.mul_le_right.trans ((mem_support_le _ v.n.property.1 _).mp hp)) hdfle

lemma exp_zero (I : Ideal (𝓞 F)) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∉ support I) : idealPrimeExponent p.asIdeal I = 0 := by
  apply Multiset.count_eq_zero.mpr
  simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hp

private theorem branchLocalFactor_coordinateRepresentative_product (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : ExteriorPrime A) (hψ : (ψ p).IsPrimitive) :
    branchLocalFactor A G σ ψ m D b p (coordinateRepresentative A G U m D b v) =
      (if p ∈ extSupport A D.h \ extSupport A b.f then 1 - (idealNorm p.val.asIdeal : ℂ)⁻¹ else 1) *
      (idealNorm p.val.asIdeal : ℂ) ^ (-(idealPrimeExponent p.val.asIdeal v.n.val : ℤ)) *
      (if p ∈ extSupport A v.c then (Real.sqrt (idealNorm p.val.asIdeal) : ℂ)⁻¹ else 1) *
      (if p ∈ extSupport A D.d then omegaScalar A σ ψ p * symbol A σ p (dArgument A G U m D b v p) else 1) *
      (if p ∈ extSupport A b.f then scalar A σ ψ p (rowIndex A m p.val) (idealPrimeExponent p.val.asIdeal v.a.val) *
        symbol A σ p (fArgument A G U m D b v p) ^ phaseExponent (rowIndex A m p.val) (idealPrimeExponent p.val.asIdeal v.a.val) else 1) *
      (if p ∈ extSupport A v.c then gaussTwo A σ ψ p * symbol A σ p (cArgument A G U m D b v p) ^ 2 else 1) := by
  rw [branchLocalFactor_coordinateRepresentative_exact A G U σ ψ m D b v p hψ]
  simp only [Finset.mem_sdiff, mem_extSupport]
  by_cases hd : p.val ∈ support D.d.val
  · obtain ⟨hh, hf⟩ := df_disjoint A G m D b p hd
    obtain ⟨hc, hn⟩ := cn_disjoint A G m D b v p (Or.inl hd)
    simp [hd, hh, hf, hc, exp_zero _ _ hn]
  · by_cases hf : p.val ∈ support b.f.val
    · obtain ⟨hc, hn⟩ := cn_disjoint A G m D b v p (Or.inr hf)
      simp [hd, hf, hc, exp_zero _ _ hn]
    · simp only [hd, hf, if_false, not_false_eq_true, and_true, mul_one]
      split_ifs <;> ring

private lemma ext_sdiff_prod (A : SArithmeticData F) (I J : A.Exterior)
    {M : Type*} [CommMonoid M] (f : HeightOneSpectrum (𝓞 F) → M) :
    (∏ p ∈ extSupport A I \ extSupport A J, f p.val) =
      ∏ p ∈ support I.val \ support J.val, f p := by
  apply Finset.prod_bij (fun p _ => p.val)
  · intro p hp; simpa only [Finset.mem_sdiff, mem_extSupport] using hp
  · intro p hp q hq he; exact Subtype.ext he
  · intro p hp
    refine ⟨⟨p, support_outside A I p (Finset.mem_sdiff.mp hp).1⟩, ?_, rfl⟩
    simpa only [Finset.mem_sdiff, mem_extSupport] using hp
  · intro p hp; rfl

private theorem branch_coefficient_exact_from_local (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) :
    branchCoefficient A G σ ψ m D b (coordinateRepresentative A G U m D b v) =
      exactCoefficient A G U σ ψ m D b v := by
  let s := extSupport A D.d ∪ extSupport A b.f ∪ extSupport A D.h ∪ extSupport A v.c ∪ extSupport A v.n
  have hs (I : A.Exterior) (hI : I = D.d ∨ I = b.f ∨ I = D.h ∨ I = v.c ∨ I = v.n) :
      extSupport A I ⊆ s := by
    rcases hI with rfl | rfl | rfl | rfl | rfl <;> intro p hp <;> simp only [s, Finset.mem_union] <;> tauto
  rw [branchCoefficient_coordinateRepresentative_eq_prod A G U σ ψ m D b v s (by
    intro p hp; simpa only [s, Finset.mem_union, mem_extSupport] using hp)]
  simp_rw [branchLocalFactor_coordinateRepresentative_product A G U σ ψ m D b v _ (hψ _)]
  simp only [Finset.prod_mul_distrib]
  have hn : (∏ p ∈ s, (idealNorm p.val.asIdeal : ℂ) ^ (-(idealPrimeExponent p.val.asIdeal v.n.val : ℤ))) =
      (A.exteriorNorm v.n : ℂ)⁻¹ := by
    have he : (∏ p ∈ s, (idealNorm p.val.asIdeal : ℂ) ^ idealPrimeExponent p.val.asIdeal v.n.val) =
        (A.exteriorNorm v.n : ℂ) := by
      change (∏ p ∈ s, (idealNorm p.val.asIdeal : ℂ) ^ idealPrimeExponent p.val.asIdeal v.n.val) = (idealNorm v.n.val : ℂ)
      rw [norm_prod v.n.val v.n.property.1, ← ext_prod_val A v.n (fun p => (idealNorm p.asIdeal : ℂ) ^ idealPrimeExponent p.asIdeal v.n.val)]
      symm
      apply Finset.prod_subset (hs v.n (by tauto))
      intro p hp hn
      simp [exp_zero _ _ (fun h => hn ((mem_extSupport A v.n p).mpr h))]
    simp_rw [zpow_neg, zpow_natCast]
    rw [Finset.prod_inv_distrib, he]
  have hc : (∏ p ∈ s, if p ∈ extSupport A v.c then (Real.sqrt (idealNorm p.val.asIdeal) : ℂ)⁻¹ else 1) =
      (Real.sqrt (A.exteriorNorm v.c) : ℂ)⁻¹ := by
    rw [extend_prod s _ (hs v.c (by tauto)), Finset.prod_inv_distrib, ext_prod_val A v.c (fun p => (Real.sqrt (idealNorm p.asIdeal) : ℂ)),
      ← sqrt_norm_prod v.c.val v.c.property.1 v.c_squarefree]
  rw [hn, hc,
    extend_prod s _ (Finset.sdiff_subset.trans (hs D.h (by tauto))),
    extend_prod s _ (hs D.d (by tauto)), extend_prod s _ (hs b.f (by tauto)),
    extend_prod s _ (hs v.c (by tauto)), ext_sdiff_prod A D.h b.f (fun p => 1 - (idealNorm p.asIdeal : ℂ)⁻¹), ext_prod, ext_prod, ext_prod]
  unfold exactCoefficient
  simp only [div_eq_mul_inv, mul_inv_rev, supportPrime]
  ring

end CanonicalCoefficientProof

theorem branch_coefficient_exact (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) :
    branchCoefficient A G σ ψ m D b (coordinateRepresentative A G U m D b v) =
      exactCoefficient A G U σ ψ m D b v := by
  exact CanonicalCoefficientProof.branch_coefficient_exact_from_local A G U σ ψ hψ m D b v

theorem branches_finite (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) :
    Finite (Branch A G m D) := by
  letI := UniqueFactorizationMonoid.fintypeSubtypeDvd (idealRadical D.h.val)
    (idealRadical_squarefree_nonzero D.h.val D.h.property.1).2
  apply Finite.of_injective
    (fun b : Branch A G m D => (⟨b.f.val, b.divides_radical⟩ :
      {I : Ideal (𝓞 F) // I ∣ idealRadical D.h.val}))
  intro b₁ b₂ h
  have hv : b₁.f.val = b₂.f.val := congrArg
    (fun z : {I : Ideal (𝓞 F) // I ∣ idealRadical D.h.val} => z.val) h
  have hf : b₁.f = b₂.f := Subtype.ext hv
  cases b₁
  cases b₂
  cases hf
  rfl

def exteriorLocalFactor (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (p : ExteriorPrime A) (x : Fˣ) : ℂ :=
  if p.val ∈ support D.rowIdeal.val then
    sexticReflectedDigitModel (residueCharacter A σ p) (ψ p)
      (rowIndex A m p.val) (order p.val x + 2)
      (unitResidue p.val (localUnit A G p x))
  else sphericalFactor A G σ ψ p x

def exteriorCoefficient (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) (x : Fˣ) : ℂ :=
  ∏ᶠ p : ExteriorPrime A, exteriorLocalFactor A G σ ψ m D p x

theorem order_finite_support (x : Fˣ) :
    {p : HeightOneSpectrum (𝓞 F) | order p x ≠ 0}.Finite := by
  apply ((HeightOneSpectrum.Support.finite (𝓞 F) (x : F)).union
    (HeightOneSpectrum.Support.finite (𝓞 F) ((x : F)⁻¹))).subset
  intro p hp
  have hn : p.valuation F (x : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
  have hv : p.valuation F (x : F) ≠ 1 := by
    intro h
    exact hp (by simp [order, h])
  rcases lt_or_gt_of_ne hv with h | h
  · right
    change 1 < p.valuation F ((x : F)⁻¹)
    rw [map_inv₀]
    exact (one_lt_inv₀ (pos_iff_ne_zero.mpr hn)).mpr h
  · exact Or.inl h

theorem branchLocalFactor_finite_support (A : SArithmeticData F)
    (G : AllowedRecipe A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (x : Fˣ) :
    {p : ExteriorPrime A | branchLocalFactor A G σ ψ m D b p x ≠ 1}.Finite := by
  have hs := ((support D.h.val ∪ support D.d.val ∪ support b.f.val).finite_toSet.union
    (order_finite_support x)).preimage
      (f := fun p : ExteriorPrime A => p.val) Subtype.val_injective.injOn
  apply hs.subset
  intro p hp
  by_contra h
  have hp' : p.val ∉ support D.h.val ∧ p.val ∉ support D.d.val ∧
      p.val ∉ support b.f.val ∧ order p.val x = 0 := by
    simpa only [Set.mem_preimage, Set.mem_union, Finset.mem_coe, Finset.mem_union,
      Set.mem_setOf_eq, not_or, not_not, and_assoc] using h
  apply hp
  simp [branchLocalFactor, hp'.1, hp'.2.1, hp'.2.2.1, sphericalFactor,
    hp'.2.2.2, sexticSphericalCoefficient]

lemma char_pow_six {k : Type*} [Field k] (χ : MulChar k ℂ)
    (hχ : orderOf χ = 6) (u : k) (hu : u ≠ 0) : χ u ^ 6 = 1 := by
  have h := congrArg (fun c : MulChar k ℂ => c u) (pow_orderOf_eq_one χ)
  simpa [hχ, MulChar.pow_apply' χ (by norm_num : (6 : ℕ) ≠ 0),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hu)] using h
private lemma digits_sixth {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (hχ : orderOf χ = 6)
    (j : Fin 6) (e : ℤ) (t u : k) (hu : u ≠ 0) :
    sexticReflectedNonzeroDigits χ ψ j e (u ^ 6 * t) =
      sexticReflectedNonzeroDigits χ ψ j e t := by
  have hu6 : u ^ 6 ≠ 0 := pow_ne_zero _ hu
  have hc : χ (u ^ 6) = 1 := by rw [map_pow, char_pow_six χ hχ u hu]
  have hi : χ⁻¹ (u ^ 6) = 1 := by rw [MulChar.inv_apply_eq_inv', hc, inv_one]
  have hh : (χ u ^ j.val) ^ 6 = 1 := by
    rw [← pow_mul, mul_comm j.val 6, pow_mul, char_pow_six χ hχ u hu, one_pow]
  have hm (v : k) : sexticFourierMask χ ψ j (u ^ 6 * v) = sexticFourierMask χ ψ j v := by
    have hz : u ^ 6 * v = 0 ↔ v = 0 := mul_eq_zero.trans (by simp [hu6])
    simp only [sexticFourierMask, hz]
    split_ifs <;> simp_all [map_mul, MulChar.pow_apply', MulChar.inv_apply_eq_inv', map_pow]
  simp only [sexticReflectedNonzeroDigits, map_mul, hc, one_mul]
  congr 1
  symm
  apply Finset.sum_bij (fun v _ => u ^ 6 * v)
  · intro v hv
    simpa [Finset.mem_erase, hu6] using hv
  · intro v hv w hw h
    exact mul_left_cancel₀ hu6 h
  · intro w hw
    refine ⟨w / u ^ 6, ?_, ?_⟩
    · simpa [Finset.mem_erase, hu6] using hw
    · exact mul_div_cancel₀ _ hu6
  · intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    simp only [hm, map_mul, hc, one_mul]
    congr 1
    split_ifs
    · congr 1
      field_simp
    · rfl
lemma ord_mul (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
    order p (x * y) = order p x + order p y := by
  simp only [order, Units.val_mul, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
    ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]
lemma ord_zpow (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) (n : ℤ) :
    order p (x ^ n) = n * order p x := by
  simp only [order, Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow,
    smul_eq_mul]
  ring
lemma reduction_spec (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ)
    (hx : order p x = 0) : IsUnitResidue p x (unitResidue p x) := by
  simpa only [unitResidue, dif_pos hx] using (existsUnique_unitResidue p x hx).exists.choose_spec
lemma reduction_mul (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ)
    (hx : order p x = 0) (hy : order p y = 0) :
    unitResidue p (x * y) = unitResidue p x * unitResidue p y := by
  have hxy : order p (x * y) = 0 := by rw [ord_mul, hx, hy, add_zero]
  apply (existsUnique_unitResidue p (x * y) hxy).unique (reduction_spec p (x * y) hxy)
  obtain ⟨a, b, ha, hb, hx', hrx⟩ := reduction_spec p x hx
  obtain ⟨c, d, hc, hd, hy', hry⟩ := reduction_spec p y hy
  refine ⟨a * c, b * d, ?_, ?_, ?_, ?_⟩
  · exact fun h => (p.isPrime.mem_or_mem h).elim ha hc
  · exact fun h => (p.isPrime.mem_or_mem h).elim hb hd
  · simp only [Units.val_mul, hx', hy', map_mul, mul_div_mul_comm]
  · rw [hrx, hry, map_mul, map_mul, mul_div_mul_comm]
private lemma reduction_mul_unit (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ)
    (hx : order p x = 0) : unitResidue p (x * y) = unitResidue p x * unitResidue p y := by
  by_cases hy : order p y = 0
  · exact reduction_mul p x y hx hy
  · have hxy : order p (x * y) ≠ 0 := by simpa only [ord_mul, hx, zero_add] using hy
    simp only [unitResidue, dif_neg hxy, dif_neg hy, mul_zero]
lemma reduction_one (p : HeightOneSpectrum (𝓞 F)) : unitResidue p (1 : Fˣ) = 1 := by
  have h1 : order p (1 : Fˣ) = 0 := by simp [order]
  apply (existsUnique_unitResidue p 1 h1).unique (reduction_spec p 1 h1)
  refine ⟨1, 1, p.isPrime.one_notMem, p.isPrime.one_notMem, ?_, ?_⟩ <;> simp
lemma reduction_pow (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ)
    (hx : order p x = 0) (n : ℕ) : unitResidue p (x ^ n) = unitResidue p x ^ n := by
  have hp (n : ℕ) : order p (x ^ n) = 0 := by
    rw [← zpow_natCast, ord_zpow, hx, mul_zero]
  induction n with
  | zero => simp [reduction_one]
  | succ n ih => rw [pow_succ, reduction_mul p _ _ (hp n) hx, ih, pow_succ]
lemma char_order (A : SArithmeticData F) (σ : F →+* ℂ) (p : ExteriorPrime A) :
    orderOf (residueCharacter A σ p) = 6 := by
  apply DHCubic.orderOf_normalizedSextic_complex F A p.val p.property σ
  exact (DHCubic.existsUnique_normalizedSextic F A p.val p.property).exists.choose_spec
lemma unit_ord (A : SArithmeticData F) (p : ExteriorPrime A) (u : A.U) :
    order p.val u.val = 0 := by
  have hv : p.val.valuation F (u.val : F) = 1 := u.property p.val p.property
  simp [order, hv]
private lemma local_factor_sixth (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (p : ExteriorPrime A) (x : Fˣ) (u : A.U) :
    branchLocalFactor A G σ ψ m D b p (x * u.val ^ 6) =
      branchLocalFactor A G σ ψ m D b p x := by
  have ho : order p.val (x * u.val ^ 6) = order p.val x := by
    rw [ord_mul, ← zpow_natCast, ord_zpow, unit_ord, mul_zero, add_zero]
  have hl : localUnit A G p (x * u.val ^ 6) = u.val ^ 6 * localUnit A G p x := by
    simp only [localUnit, ho, div_eq_mul_inv]; ac_rfl
  have hr : unitResidue p.val (localUnit A G p (x * u.val ^ 6)) =
      unitResidue p.val u.val ^ 6 * unitResidue p.val (localUnit A G p x) := by
    rw [hl, reduction_mul_unit]
    · rw [reduction_pow p.val u.val (unit_ord A p u)]
    · rw [← zpow_natCast, ord_zpow, unit_ord, mul_zero]
  have hc : symbol A σ p (localUnit A G p (x * u.val ^ 6)) =
      symbol A σ p (localUnit A G p x) := by
    simp only [symbol, hr, map_mul, map_pow]
    rw [char_pow_six _ (char_order A σ p) _ (unitResidue_ne_zero _ _ (unit_ord A p u)), one_mul]
  simp only [branchLocalFactor, ho, hr]
  split_ifs
  · exact digits_sixth _ _ (char_order A σ p) _ _ _ _
      (unitResidue_ne_zero _ _ (unit_ord A p u))
  · simp only [sphericalFactor, ho, hc]
  · simp only [sphericalFactor, ho, hc]

private lemma exterior_local_factor_sixth (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (p : ExteriorPrime A) (x : Fˣ) (u : A.U) :
    exteriorLocalFactor A G σ ψ m D p (x * u.val ^ 6) =
      exteriorLocalFactor A G σ ψ m D p x := by
  have ho : order p.val (x * u.val ^ 6) = order p.val x := by
    rw [ord_mul, ← zpow_natCast, ord_zpow, unit_ord, mul_zero, add_zero]
  have hl : localUnit A G p (x * u.val ^ 6) = u.val ^ 6 * localUnit A G p x := by
    simp only [localUnit, ho, div_eq_mul_inv]; ac_rfl
  have hr : unitResidue p.val (localUnit A G p (x * u.val ^ 6)) =
      unitResidue p.val u.val ^ 6 * unitResidue p.val (localUnit A G p x) := by
    rw [hl, reduction_mul_unit]
    · rw [reduction_pow p.val u.val (unit_ord A p u)]
    · rw [← zpow_natCast, ord_zpow, unit_ord, mul_zero]
  have hc : symbol A σ p (localUnit A G p (x * u.val ^ 6)) =
      symbol A σ p (localUnit A G p x) := by
    simp only [symbol, hr, map_mul, map_pow]
    rw [char_pow_six _ (char_order A σ p) _ (unitResidue_ne_zero _ _ (unit_ord A p u)), one_mul]
  simp only [exteriorLocalFactor, ho, hr]
  split_ifs
  · simp only [sexticReflectedDigitModel]
    rw [digits_sixth _ _ (char_order A σ p) _ _ _ _
      (unitResidue_ne_zero _ _ (unit_ord A p u))]
    simp only [map_mul, map_pow]
    rw [char_pow_six _ (char_order A σ p) _
      (unitResidue_ne_zero _ _ (unit_ord A p u)), one_mul]
  · simp only [sphericalFactor, ho, hc]

theorem branchCoefficient_eq_of_rel (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (x y : Fˣ)
    (h : QuotientGroup.leftRel (ThetaReflectionData.rationalGamma A) x y) :
    branchCoefficient A G σ ψ m D b x = branchCoefficient A G σ ψ m D b y := by
  have hh : x⁻¹ * y ∈ A.U.map (powMonoidHom 6) := by
    simpa only [QuotientGroup.leftRel_apply, ThetaReflectionData.rationalGamma] using h
  obtain ⟨u, hu, he⟩ := hh
  have hy : y = x * u ^ 6 := by
    change u ^ 6 = x⁻¹ * y at he
    rw [he]; group
  rw [hy]
  unfold branchCoefficient
  apply finprod_congr
  intro p
  exact (local_factor_sixth A G σ ψ m D b p x ⟨u, hu⟩).symm

def branchFrequencyCoefficient (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) : ThetaReflectionData.Frequency A → ℂ :=
  Quotient.lift (branchCoefficient A G σ ψ m D b)
    (branchCoefficient_eq_of_rel A G σ ψ m D b)

theorem exteriorCoefficient_eq_of_rel (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) (x y : Fˣ)
    (h : QuotientGroup.leftRel (ThetaReflectionData.rationalGamma A) x y) :
    exteriorCoefficient A G σ ψ m D x = exteriorCoefficient A G σ ψ m D y := by
  have hh : x⁻¹ * y ∈ A.U.map (powMonoidHom 6) := by
    simpa only [QuotientGroup.leftRel_apply, ThetaReflectionData.rationalGamma] using h
  obtain ⟨u, hu, he⟩ := hh
  have hy : y = x * u ^ 6 := by
    change u ^ 6 = x⁻¹ * y at he
    rw [he]; group
  rw [hy]
  unfold exteriorCoefficient
  apply finprod_congr
  intro p
  exact (exterior_local_factor_sixth A G σ ψ m D p x ⟨u, hu⟩).symm

def exteriorFrequencyCoefficient (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) :
    ThetaReflectionData.Frequency A → ℂ :=
  Quotient.lift (exteriorCoefficient A G σ ψ m D)
    (exteriorCoefficient_eq_of_rel A G σ ψ m D)

private lemma rowIndex_d (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (p : ExteriorPrime A) (hp : p.val ∈ support D.d.val) : rowIndex A m p.val = 1 := by
  have hh := exponent_zero _ _ (disjoint_support _ _ D.d.property.1 D.h.property.1
    (by rw [sup_comm]; exact D.coprime) p.val hp)
  have hd := exponent_one _ D.d.property.1 D.squarefree p.val hp
  have hr : order p.val (ThetaReflectionData.rowUnit A m) = 1 := by
    rw [D.row_eq, order_mul, order_unit, generator_order, D.factorization]
    simp only [idealPrimeExponent,
      UniqueFactorizationMonoid.normalizedFactors_mul D.h.property.1 D.d.property.1,
      Multiset.count_add] at *
    rw [hh, hd]; norm_num
  apply Fin.ext
  simp [rowIndex, hr]

 def exteriorSupport (A : SArithmeticData F) (I : A.Exterior) :
    Finset (ExteriorPrime A) :=
  (support I.val).attach.map ⟨supportPrime A I, by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun z : ExteriorPrime A => z.val) h⟩

 lemma mem_exteriorSupport (A : SArithmeticData F) (I : A.Exterior)
    (p : ExteriorPrime A) : p ∈ exteriorSupport A I ↔ p.val ∈ support I.val := by
  simp only [exteriorSupport, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨q, rfl⟩; exact q.property
  · intro h
    exact ⟨⟨p.val,h⟩, Subtype.ext rfl⟩

 def primeProduct (A : SArithmeticData F) (s : Finset (ExteriorPrime A)) :
    A.Exterior := ⟨∏ p ∈ s, p.val.asIdeal, by
  constructor
  · exact Finset.prod_ne_zero_iff.mpr (fun p _ => p.val.ne_bot)
  · apply Ideal.isCoprime_iff_sup_eq.mp
    apply IsCoprime.prod_left
    intro p hp
    exact Ideal.isCoprime_iff_sup_eq.mpr (primeIdeal A p).property.2⟩

private lemma primeProduct_factors (A : SArithmeticData F) (s : Finset (ExteriorPrime A)) :
    UniqueFactorizationMonoid.normalizedFactors (primeProduct A s).val =
      s.val.map (fun p => p.val.asIdeal) := by
  apply UniqueFactorizationMonoid.normalizedFactors_prod_of_prime
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
  exact q.val.prime

 lemma primeProduct_support (A : SArithmeticData F) (s : Finset (ExteriorPrime A)) :
    exteriorSupport A (primeProduct A s) = s := by
  ext p
  rw [mem_exteriorSupport]
  simp only [support, Finset.mem_preimage, idealPrimeSupport, primeProduct_factors,
    Multiset.mem_toFinset, Multiset.mem_map]
  constructor
  · rintro ⟨q, hq, he⟩
    have h : q = p := Subtype.ext (HeightOneSpectrum.asIdeal_injective he)
    simpa [h] using hq
  · intro hp; exact ⟨p,hp,rfl⟩

private lemma exteriorSupport_injective (A : SArithmeticData F) (I J : A.Exterior)
    (hI : Squarefree I.val) (hJ : Squarefree J.val)
    (h : exteriorSupport A I = exteriorSupport A J) : I = J := by
  have hs : support I.val = support J.val := by
    ext p
    by_cases hp : p ∈ A.Sf
    · have hi : p ∉ support I.val := fun hi => support_outside A I p hi hp
      have hj : p ∉ support J.val := fun hj => support_outside A J p hj hp
      simp [hi,hj]
    · rw [← mem_exteriorSupport A I ⟨p,hp⟩, h, mem_exteriorSupport A J ⟨p,hp⟩]
  have hps : idealPrimeSupport I.val = idealPrimeSupport J.val := by
    ext p
    by_cases hp : ∃ q : HeightOneSpectrum (𝓞 F), q.asIdeal = p
    · obtain ⟨q,rfl⟩ := hp
      simpa only [support, Finset.mem_preimage] using (Finset.ext_iff.mp hs q)
    · have hn (K : Ideal (𝓞 F)) : p ∉ idealPrimeSupport K := by
        intro h
        have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor p
          (Multiset.mem_toFinset.mp h)
        exact hp ⟨⟨p, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩, rfl⟩
      simp [hn]
  apply Subtype.ext
  have ni := UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors I.property.1 |>.mp hI
  have nj := UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors J.property.1 |>.mp hJ
  have hfac : UniqueFactorizationMonoid.normalizedFactors I.val =
      UniqueFactorizationMonoid.normalizedFactors J.val := by
    have hh := congrArg Finset.val hps
    simpa only [idealPrimeSupport, Multiset.toFinset_val, ni.dedup, nj.dedup] using hh
  exact associated_iff_eq.mp ((UniqueFactorizationMonoid.prod_normalizedFactors I.property.1).symm.trans
    (hfac ▸ UniqueFactorizationMonoid.prod_normalizedFactors J.property.1))

 lemma primeProduct_squarefree (A : SArithmeticData F) (s : Finset (ExteriorPrime A)) :
    Squarefree (primeProduct A s).val := by
  apply (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
    (primeProduct A s).property.1).mpr
  rw [primeProduct_factors]
  exact s.nodup.map (by
    intro p q h
    exact Subtype.ext (HeightOneSpectrum.asIdeal_injective h))

private lemma radical_product_eq (A : SArithmeticData F) (I : A.Exterior) :
    (primeProduct A (exteriorSupport A I)).val = idealRadical I.val := by
  change (∏ p ∈ exteriorSupport A I, p.val.asIdeal) = ∏ p ∈ idealPrimeSupport I.val, p
  unfold exteriorSupport
  rw [Finset.prod_map]
  change (∏ p ∈ (support I.val).attach, p.val.asIdeal) = _
  rw [Finset.prod_attach]
  apply Finset.prod_bij (fun p _ => p.asIdeal)
  · intro p hp
    simpa only [support, Finset.mem_preimage] using hp
  · intro p hp q hq he
    exact HeightOneSpectrum.asIdeal_injective he
  · intro p hp
    have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor p
      (Multiset.mem_toFinset.mp hp)
    refine ⟨⟨p, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩, ?_, rfl⟩
    simpa only [support, Finset.mem_preimage] using hp
  · intro p hp; rfl

 lemma primeProduct_dvd_radical (A : SArithmeticData F) (I : A.Exterior)
    (s : Finset (ExteriorPrime A)) (hs : s ⊆ exteriorSupport A I) :
    (primeProduct A s).val ∣ idealRadical I.val := by
  rw [← radical_product_eq A I]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hs

private lemma support_row (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (p : ExteriorPrime A) :
    p.val ∈ support D.rowIdeal.val ↔ p.val ∈ support D.h.val ∨ p.val ∈ support D.d.val := by
  simp only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset,
    D.factorization, UniqueFactorizationMonoid.normalizedFactors_mul
      D.h.property.1 D.d.property.1, Multiset.mem_add]

 def nonzeroFactor (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (p : ExteriorPrime A) (x : Fˣ) : ℂ :=
  sexticReflectedNonzeroDigits (residueCharacter A σ p) (ψ p)
    (rowIndex A m p.val) (order p.val x + 2) (unitResidue p.val (localUnit A G p x))

 def zeroFactor (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (p : ExteriorPrime A) (x : Fˣ) : ℂ :=
  sexticFourierMask (residueCharacter A σ p) (ψ p) (rowIndex A m p.val) 0 *
    sphericalFactor A G σ ψ p x

private lemma zeroFactor_zero (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (p : ExteriorPrime A) (x : Fˣ)
    (h : rowIndex A m p.val ≠ 0) : zeroFactor A G σ ψ m p x = 0 := by
  have hj : (rowIndex A m p.val).val ≠ 0 := by
    intro hh; exact h (Fin.ext hh)
  simp [zeroFactor, sexticFourierMask, hj]

private lemma local_expansion (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (p : ExteriorPrime A) (x : Fˣ) (hp : p.val ∈ support D.rowIdeal.val) :
    exteriorLocalFactor A G σ ψ m D p x =
      nonzeroFactor A G σ ψ m p x + zeroFactor A G σ ψ m p x := by
  simp [exteriorLocalFactor, hp, nonzeroFactor, zeroFactor, sexticReflectedDigitModel,
    sphericalFactor, symbol]

private lemma branchLocalFactor_cases (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (p : ExteriorPrime A) (x : Fˣ) :
    branchLocalFactor A G σ ψ m D b p x =
      if p ∈ exteriorSupport A D.h then
        if p ∈ exteriorSupport A b.f then nonzeroFactor A G σ ψ m p x
        else zeroFactor A G σ ψ m p x
      else exteriorLocalFactor A G σ ψ m D p x := by
  by_cases hh : p.val ∈ support D.h.val
  · by_cases hf : p.val ∈ support b.f.val
    · simp [branchLocalFactor, mem_exteriorSupport, hh, hf, nonzeroFactor]
    · have hd := disjoint_support _ _ D.h.property.1 D.d.property.1 D.coprime p.val hh
      have hj : rowIndex A m p.val = 0 := by
        by_contra hj
        exact hf (b.mandatory p.val hh hj)
      have hcard : Fintype.card (DHCubic.Residue F p.val) = Ideal.absNorm p.val.asIdeal := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      simp [branchLocalFactor, mem_exteriorSupport, hh, hf, hd, zeroFactor, hj,
        sexticFourierMask, idealNorm, hcard]
  · have hf : p.val ∉ support b.f.val := fun hf => hh (f_in_h A G m D b p.val hf)
    by_cases hd : p.val ∈ support D.d.val
    · have hj := rowIndex_d A G m D p hd
      have hr := (support_row A G m D p).mpr (Or.inr hd)
      simp [branchLocalFactor, mem_exteriorSupport, hh, hf, hd,
        exteriorLocalFactor, hr, sexticReflectedDigitModel_nonzero_mask, hj]
    · have hr : p.val ∉ support D.rowIdeal.val := by
        simpa [support_row, hh, hd]
      simp [branchLocalFactor, mem_exteriorSupport, hh, hf, hd, exteriorLocalFactor, hr]

lemma finite_split {P : Type*} [DecidableEq P] (s : Finset P) (f : P → ℂ)
    (hf : Function.HasFiniteMulSupport f) :
    (∏ᶠ p, f p) = (∏ p ∈ s, f p) * ∏ᶠ p, if p ∈ s then 1 else f p := by
  let g := fun p => if p ∈ s then f p else 1
  let h := fun p => if p ∈ s then 1 else f p
  have hg : Function.mulSupport g ⊆ s := by
    intro p hp
    by_contra hn
    exact hp (by simp [g, show p ∉ s from hn])
  have hh : Function.HasFiniteMulSupport h := by
    apply hf.subset
    intro p hp
    by_contra hn
    exact hp (by simp only [Function.mem_mulSupport, not_not] at hn; simp [h, hn])
  have he : f = fun p => g p * h p := by
    funext p; simp [g, h]; split_ifs <;> simp
  calc
    (∏ᶠ p, f p) = ∏ᶠ p, g p * h p := by congr 1
    _ = (∏ᶠ p, g p) * ∏ᶠ p, h p := finprod_mul_distrib (s.finite_toSet.subset hg) hh
    _ = (∏ p ∈ s, f p) * ∏ᶠ p, h p := by
      rw [finprod_eq_prod_of_mulSupport_subset g hg]
      congr 1
      exact Finset.prod_congr rfl (fun p hp => by simp [g, hp])

lemma exteriorLocalFactor_finite (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) (x : Fˣ) :
    Function.HasFiniteMulSupport (fun p => exteriorLocalFactor A G σ ψ m D p x) := by
  have hs := ((support D.rowIdeal.val).finite_toSet.union (order_finite_support x)).preimage
    (f := fun p : ExteriorPrime A => p.val) Subtype.val_injective.injOn
  apply hs.subset
  intro p hp
  by_contra hn
  have hh : p.val ∉ support D.rowIdeal.val ∧ order p.val x = 0 := by
    simpa only [Set.mem_preimage, Set.mem_union, Finset.mem_coe, Set.mem_setOf_eq,
      not_or, not_not] using hn
  exact hp (by simp [exteriorLocalFactor, hh.1, sphericalFactor, hh.2, sexticSphericalCoefficient])

private lemma branchProduct_eq (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (x : Fˣ) :
    branchCoefficient A G σ ψ m D b x =
      (∏ p ∈ exteriorSupport A D.h,
        if p ∈ exteriorSupport A b.f then nonzeroFactor A G σ ψ m p x
        else zeroFactor A G σ ψ m p x) *
      ∏ᶠ p : ExteriorPrime A, if p ∈ exteriorSupport A D.h then 1
        else exteriorLocalFactor A G σ ψ m D p x := by
  rw [branchCoefficient, finite_split (exteriorSupport A D.h) _
    (branchLocalFactor_finite_support A G σ ψ m D b x)]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [branchLocalFactor_cases, if_pos hp]
  · apply finprod_congr
    intro p
    by_cases hp : p ∈ exteriorSupport A D.h
    · simp [hp]
    · simp [hp, branchLocalFactor_cases]

 def subsetBranch (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (s : Finset (ExteriorPrime A)) (hs : s ⊆ exteriorSupport A D.h)
    (hm : ∀ p ∈ exteriorSupport A D.h, rowIndex A m p.val ≠ 0 → p ∈ s) :
    Branch A G m D where
  f := primeProduct A s
  squarefree := primeProduct_squarefree A s
  divides_radical := primeProduct_dvd_radical A D.h s hs
  mandatory := by
    intro p hp hj
    let q : ExteriorPrime A := ⟨p, support_outside A D.h p hp⟩
    have hq := hm q ((mem_exteriorSupport A D.h q).mpr hp) hj
    exact (mem_exteriorSupport A (primeProduct A s) q).mp (by rw [primeProduct_support]; exact hq)

private lemma branchSupport_sub (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) : exteriorSupport A b.f ⊆ exteriorSupport A D.h := by
  intro p hp
  exact (mem_exteriorSupport A D.h p).mpr (f_in_h A G m D b p.val
    ((mem_exteriorSupport A b.f p).mp hp))

private lemma branchSupport_injective (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b c : Branch A G m D) (h : exteriorSupport A b.f = exteriorSupport A c.f) : b = c := by
  have hf := exteriorSupport_injective A b.f c.f b.squarefree c.squarefree h
  cases b; cases c; cases hf; rfl

private lemma branchChoice_sum (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) (x : Fˣ) :
    letI := branches_finite A G m D
    letI : Fintype (Branch A G m D) := Fintype.ofFinite _
    (∑ b : Branch A G m D, ∏ p ∈ exteriorSupport A D.h,
      if p ∈ exteriorSupport A b.f then nonzeroFactor A G σ ψ m p x
      else zeroFactor A G σ ψ m p x) =
    ∏ p ∈ exteriorSupport A D.h,
      (nonzeroFactor A G σ ψ m p x + zeroFactor A G σ ψ m p x) := by
  letI := branches_finite A G m D
  letI : Fintype (Branch A G m D) := Fintype.ofFinite _
  let H := exteriorSupport A D.h
  let a := fun p => nonzeroFactor A G σ ψ m p x
  let z := fun p => zeroFactor A G σ ψ m p x
  have hp (s : Finset (ExteriorPrime A)) (hs : s ⊆ H) :
      (∏ p ∈ s, a p) * (∏ p ∈ H \ s, z p) =
      ∏ p ∈ H, if p ∈ s then a p else z p := by
    rw [Finset.prod_ite]
    congr 1
    · congr 1; ext p; simp only [Finset.mem_filter]; exact (and_iff_right_of_imp (fun h => hs h)).symm
    · congr 1; ext p; simp
  have hm (s : Finset (ExteriorPrime A)) (hs : s ⊆ H)
      (hn : (∏ p ∈ s, a p) * (∏ p ∈ H \ s, z p) ≠ 0) :
      ∀ p ∈ H, rowIndex A m p.val ≠ 0 → p ∈ s := by
    intro p hp hj
    by_contra hh
    apply hn
    have hz : ∏ p ∈ H \ s, z p = 0 := Finset.prod_eq_zero_iff.mpr
      ⟨p, Finset.mem_sdiff.mpr ⟨hp,hh⟩, zeroFactor_zero A G σ ψ m p x hj⟩
    rw [hz, mul_zero]
  symm
  rw [Finset.prod_add]
  apply Finset.sum_bij_ne_zero (fun s hs hn =>
    subsetBranch A G m D s (Finset.mem_powerset.mp hs) (hm s (Finset.mem_powerset.mp hs) hn))
  · intro s hs hn; exact Finset.mem_univ _
  · intro s hs hn t ht hnt he
    have he' := congrArg (fun b : Branch A G m D => exteriorSupport A b.f) he
    simpa only [subsetBranch, primeProduct_support] using he'
  · intro b hb hn
    refine ⟨exteriorSupport A b.f, Finset.mem_powerset.mpr (branchSupport_sub A G m D b), ?_, ?_⟩
    · rw [hp _ (branchSupport_sub A G m D b)]; exact hn
    · apply branchSupport_injective A G m D
      exact primeProduct_support A _
  · intro s hs hn
    change (∏ p ∈ s, a p) * (∏ p ∈ H \ s, z p) = _
    rw [hp s (Finset.mem_powerset.mp hs)]
    simp only [subsetBranch, primeProduct_support]
    rfl

theorem sum_branches (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m) (x : Fˣ) :
    letI := branches_finite A G m D
    letI : Fintype (Branch A G m D) := Fintype.ofFinite _
    (∑ b : Branch A G m D, branchCoefficient A G σ ψ m D b x) =
      exteriorCoefficient A G σ ψ m D x := by
  letI := branches_finite A G m D
  letI : Fintype (Branch A G m D) := Fintype.ofFinite _
  simp_rw [branchProduct_eq]
  rw [← Finset.sum_mul, branchChoice_sum, exteriorCoefficient,
    finite_split (exteriorSupport A D.h) _ (exteriorLocalFactor_finite A G σ ψ m D x)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  apply (local_expansion A G σ ψ m D p x _).symm
  exact (support_row A G m D p).mpr
    (Or.inl ((mem_exteriorSupport A D.h p).mp hp))

private lemma residue_coprime_branch (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) : Nat.Coprime (Fintype.card (DHCubic.Residue F p.val)) 6 := by
  have hd := MulChar.orderOf_dvd_card_sub_one (DHCubic.Residue F p.val) (residueCharacter A σ p)
  rw [char_order] at hd
  obtain ⟨n, hn⟩ := hd
  have hc := Fintype.one_lt_card (α := DHCubic.Residue F p.val)
  have he : Fintype.card (DHCubic.Residue F p.val) = 6 * n + 1 := by omega
  rw [he, Nat.coprime_comm]
  simp

private lemma spherical_nonzero_support {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (e : ℤ)
    (he : sexticSphericalCoefficient χ ψ e ≠ 0) :
    0 ≤ e ∧ (e % 3 = 0 ∨ e % 3 = 1) := by
  by_contra h
  have hb : e < 0 ∨ (e % 3 ≠ 0 ∧ e % 3 ≠ 1) := by omega
  rcases hb with hb | ⟨hb, hc⟩
  · exact he (by simp [sexticSphericalCoefficient, hb])
  · exact he (by simp [sexticSphericalCoefficient, hb, hc])

theorem branchCoefficient_zero_outside (A : SArithmeticData F)
    (G : AllowedRecipe A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (ν : ThetaReflectionData.Frequency A)
    (hν : ¬ Supported A G m D b ν) :
    branchFrequencyCoefficient A G σ ψ m D b ν = 0 := by
  induction ν using Quotient.inductionOn with
  | h x =>
    change branchCoefficient A G σ ψ m D b x = 0
    by_contra hn
    have hl (p : ExteriorPrime A) : branchLocalFactor A G σ ψ m D b p x ≠ 0 := by
      intro hz
      exact hn (finprod_eq_zero _ p hz (branchLocalFactor_finite_support A G σ ψ m D b x))
    have hdigit (p : ExteriorPrime A)
        (hp : p.val ∈ support D.d.val ∪ support b.f.val) :
        0 ≤ order p.val x + 2 ∧
          ((order p.val x + 2) % 3 = 0 ∨ (order p.val x + 2) % 3 = 1) := by
      have hh := hl p
      simp only [branchLocalFactor, if_pos hp] at hh
      apply spherical_nonzero_support (residueCharacter A σ p) (ψ p) _
      intro hz
      apply hh
      simp only [sexticReflectedNonzeroDigits, hz, zero_mul]
    apply hν
    refine ⟨x, rfl, ?_, ?_, ?_⟩
    · intro p hp
      let q : ExteriorPrime A := ⟨p, support_outside A D.d p hp⟩
      have hj : rowIndex A m p = 1 := rowIndex_d A G m D q hp
      have hpq : q.val ∈ support D.d.val ∪ support b.f.val := Finset.mem_union_left _ hp
      have he := hdigit q hpq
      change 0 ≤ order p x + 2 ∧
        ((order p x + 2) % 3 = 0 ∨ (order p x + 2) % 3 = 1) at he
      have heq : order p x + 2 = 0 := by
        by_contra h
        have hpos : 0 < order p x + 2 := by omega
        have hz := sexticReflectedNonzeroDigits_eq_zero (residueCharacter A σ q) (ψ q)
          (char_order A σ q) (hψ q) (residue_coprime_branch A σ q)
          (rowIndex A m p) (order p x + 2)
          (unitResidue p (localUnit A G q x))
          (unitResidue_ne_zero p _ (localUnit_order A G q x))
          (Or.inr (Or.inr ⟨hpos, by rw [hj]; decide⟩))
        apply hl q
        simp only [branchLocalFactor, if_pos hpq]
        exact hz
      omega
    · intro p hp
      exact hdigit ⟨p, support_outside A b.f p hp⟩ (Finset.mem_union_right _ hp)
    · intro p hd hf
      have hh := hl p
      have ha : p.val ∉ support D.d.val ∪ support b.f.val := by simpa using And.intro hd hf
      have hs : sphericalFactor A G σ ψ p x ≠ 0 := by
        intro hz
        apply hh
        simp [branchLocalFactor, ha, hz]
      apply spherical_nonzero_support (residueCharacter A σ p) (ψ p) _
      intro hz
      apply hs
      simp only [sphericalFactor, hz, zero_mul]

theorem branch_frequency_coefficient_exact (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) :
    branchFrequencyCoefficient A G σ ψ m D b (coordinateFrequency A G U m D b v) =
      exactCoefficient A G U σ ψ m D b v := by
  exact branch_coefficient_exact A G U σ ψ hψ m D b v

theorem sum_branches_frequency (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (ν : ThetaReflectionData.Frequency A) :
    letI := branches_finite A G m D
    letI : Fintype (Branch A G m D) := Fintype.ofFinite _
    (∑ b : Branch A G m D, branchFrequencyCoefficient A G σ ψ m D b ν) =
      exteriorFrequencyCoefficient A G σ ψ m D ν := by
  induction ν using Quotient.inductionOn with
  | h x => exact sum_branches A G σ ψ m D x

namespace CanonicalCoordinateProof
private lemma ord_mul (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
    order p (x * y) = order p x + order p y := by
  simp only [order, Units.val_mul, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
    ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]
private lemma ord_pow (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) (n : ℕ) :
    order p (x ^ n) = (n : ℤ) * order p x := by
  simp only [order, Units.val_pow_eq_pow_val, map_pow, WithZero.log_pow, smul_eq_mul]
  ring
private lemma ord_div (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
    order p (x / y) = order p x - order p y := by
  rw [div_eq_mul_inv, ord_mul]
  simp only [order, Units.val_inv_eq_inv_val, map_inv₀, WithZero.log_inv]
  ring
private lemma ord_unit (A : SArithmeticData F) (p : ExteriorPrime A) (u : A.U) :
    order p.val u.val = 0 := by simp [order, u.property p.val p.property]

 def primeEquiv (A : SArithmeticData F) :
    ExteriorPrime A ≃ ExteriorEulerPrimeIndex.exteriorPrimeRawIndex A.cS where
  toFun p := ⟨primeIdeal A p, p.val.prime⟩
  invFun p := ⟨⟨p.val.val, Ideal.isPrime_of_prime p.property, p.property.ne_zero⟩, by
    intro h
    have hc : A.cS ≤ p.val.val := Ideal.IsPrime.prod_le
      (Ideal.isPrime_of_prime p.property) |>.mpr ⟨_, h, le_rfl⟩
    exact (Ideal.isPrime_of_prime p.property).ne_top
      (top_le_iff.mp (p.val.property.2.symm.le.trans (sup_le le_rfl hc)))⟩
  left_inv p := rfl
  right_inv p := rfl
def idealEquiv (A : SArithmeticData F) : A.Exterior ≃ (ExteriorPrime A →₀ ℕ) :=
  (ExteriorEulerPrimeIndex.exponentEquiv A.cS).trans
    (Finsupp.domCongr (primeEquiv A).symm).toEquiv

private theorem finite_order_support (A : SArithmeticData F) (x : Fˣ) :
    {p : ExteriorPrime A | order p.val x ≠ 0}.Finite := by
  have h := (HeightOneSpectrum.Support.finite (𝓞 F) (x : F)).union
    (HeightOneSpectrum.Support.finite (𝓞 F) ((x⁻¹ : Fˣ) : F))
  apply (h.preimage (f := fun p : ExteriorPrime A => p.val) Subtype.val_injective.injOn).subset
  intro p hp
  change p.val ∈ HeightOneSpectrum.Support (𝓞 F) (x : F) ∪
    HeightOneSpectrum.Support (𝓞 F) ((x⁻¹ : Fˣ) : F)
  by_contra hn
  have hle : p.val.valuation F (x : F) ≤ 1 := le_of_not_gt (fun h => hn (Or.inl h))
  have hinv : p.val.valuation F ((x⁻¹ : Fˣ) : F) ≤ 1 :=
    le_of_not_gt (fun h => hn (Or.inr h))
  have hv : p.val.valuation F (x : F) = 1 := by
    apply le_antisymm hle
    rw [Units.val_inv_eq_inv_val, map_inv₀] at hinv
    exact (inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr x.ne_zero))).mp hinv
  exact hp (by simp [order, hv])

theorem order_eq_of_frequency_eq (A : SArithmeticData F) (x y : Fˣ)
    (h : (QuotientGroup.mk x : ThetaReflectionData.Frequency A) = QuotientGroup.mk y)
    (p : ExteriorPrime A) : order p.val x = order p.val y := by
  have hr := Quotient.exact h
  change QuotientGroup.leftRel (ThetaReflectionData.rationalGamma A) x y at hr
  rw [QuotientGroup.leftRel_apply] at hr
  obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp hr
  have ho := congrArg (order p.val) he
  have hi : order p.val (x⁻¹ * y) = -order p.val x + order p.val y := by
    rw [ord_mul]
    simp only [order, Units.val_inv_eq_inv_val, map_inv₀, WithZero.log_inv]
  rw [powMonoidHom_apply, ord_pow, ord_unit A p ⟨u, hu⟩, mul_zero, hi] at ho
  omega
private lemma exp_zero (I : Ideal (𝓞 F)) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∉ support I) : idealPrimeExponent p.asIdeal I = 0 := by
  apply Multiset.count_eq_zero.mpr
  simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hp
private lemma exp_le_one {A : SArithmeticData F} (I : A.Exterior) (hs : Squarefree I.val)
    (p : HeightOneSpectrum (𝓞 F)) : idealPrimeExponent p.asIdeal I.val ≤ 1 := by
  exact Multiset.nodup_iff_count_le_one.mp
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors I.property.1 |>.mp hs) _
private lemma supported_a (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∉ support b.f.val) : p ∉ support v.a.val := by
  intro ha
  exact hp (by simpa only [support, Finset.mem_preimage] using
    v.a_supported (show p.asIdeal ∈ idealPrimeSupport v.a.val by
      simpa only [support, Finset.mem_preimage] using ha))
private lemma mem_support_iff (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (p : HeightOneSpectrum (𝓞 F)) : p ∈ support I ↔ I ≤ p.asIdeal := by
  simp only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset]
  exact Ideal.mem_normalizedFactors_iff hI |>.trans (and_iff_right p.isPrime)
private lemma coprime_parts (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) (p : HeightOneSpectrum (𝓞 F))
    (hp : p ∈ support D.d.val ∨ p ∈ support b.f.val) :
    p ∉ support v.c.val ∧ p ∉ support v.n.val := by
  have hd : D.d.val * b.f.val ≤ p.asIdeal := by
    rcases hp with hp | hp
    · exact Ideal.mul_le_left.trans ((mem_support_iff _ D.d.property.1 p).mp hp)
    · exact Ideal.mul_le_right.trans ((mem_support_iff _ b.f.property.1 p).mp hp)
  constructor <;> intro h
  · exact p.isPrime.ne_top (top_le_iff.mp (v.coprime.symm.le.trans
      (sup_le (Ideal.mul_le_left.trans ((mem_support_iff _ v.c.property.1 p).mp h)) hd)))
  · exact p.isPrime.ne_top (top_le_iff.mp (v.coprime.symm.le.trans
      (sup_le (Ideal.mul_le_right.trans ((mem_support_iff _ v.n.property.1 p).mp h)) hd)))
private lemma ideal_ext (A : SArithmeticData F) (I J : A.Exterior)
    (h : ∀ p : ExteriorPrime A, idealPrimeExponent p.val.asIdeal I.val =
      idealPrimeExponent p.val.asIdeal J.val) : I = J := by
  apply (idealEquiv A).injective
  ext p
  exact h p

private theorem coordinate_ideals_eq (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (v w : Coordinates A G m D b)
    (h : ∀ p : ExteriorPrime A,
      order p.val (coordinateRepresentative A G U m D b v) =
      order p.val (coordinateRepresentative A G U m D b w)) :
    v.a = w.a ∧ v.c = w.c ∧ v.n = w.n := by
  have ha : v.a = w.a := by
    apply ideal_ext A
    intro p
    by_cases hf : p.val ∈ support b.f.val
    · have hv := CanonicalCoefficientProof.order_coordinateRepresentative_of_mem_f A G U m D b v p hf
      have hw := CanonicalCoefficientProof.order_coordinateRepresentative_of_mem_f A G U m D b w p hf
      have hh := h p
      omega
    · rw [exp_zero _ _ (supported_a A G m D b v _ hf),
        exp_zero _ _ (supported_a A G m D b w _ hf)]
  have hcn (p : ExteriorPrime A) :
      idealPrimeExponent p.val.asIdeal v.c.val = idealPrimeExponent p.val.asIdeal w.c.val ∧
      idealPrimeExponent p.val.asIdeal v.n.val = idealPrimeExponent p.val.asIdeal w.n.val := by
    by_cases hr : p.val ∈ support D.d.val ∨ p.val ∈ support b.f.val
    · obtain ⟨hvc, hvn⟩ := coprime_parts A G m D b v p.val hr
      obtain ⟨hwc, hwn⟩ := coprime_parts A G m D b w p.val hr
      simp [exp_zero _ _ hvc, exp_zero _ _ hvn, exp_zero _ _ hwc, exp_zero _ _ hwn]
    · push Not at hr
      have hv := CanonicalCoefficientProof.order_coordinateRepresentative_of_not_mem A G U m D b v p hr.1 hr.2
      have hw := CanonicalCoefficientProof.order_coordinateRepresentative_of_not_mem A G U m D b w p hr.1 hr.2
      have hvc := exp_le_one v.c v.c_squarefree p.val
      have hwc := exp_le_one w.c w.c_squarefree p.val
      have hh := h p
      constructor <;> omega
  exact ⟨ha, ideal_ext A _ _ (fun p => (hcn p).1),
    ideal_ext A _ _ (fun p => (hcn p).2)⟩

private theorem coordinateFrequency_injective (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D) :
    Function.Injective (coordinateFrequency A G U m D b) := by
  intro v w h
  have hi := coordinate_ideals_eq A G U m D b v w
    (order_eq_of_frequency_eq A _ _ h)
  obtain ⟨ha, hc, hn⟩ := hi
  have he : v.epsilon = w.epsilon := by
    have hr := Quotient.exact h
    change QuotientGroup.leftRel (ThetaReflectionData.rationalGamma A)
      (coordinateRepresentative A G U m D b v)
      (coordinateRepresentative A G U m D b w) at hr
    rw [QuotientGroup.leftRel_apply] at hr
    have hr' : (U.representative v.epsilon).val⁻¹ * (U.representative w.epsilon).val ∈
        ThetaReflectionData.rationalGamma A := by
      have eqr : (coordinateRepresentative A G U m D b v)⁻¹ *
          coordinateRepresentative A G U m D b w =
          (U.representative v.epsilon).val⁻¹ * (U.representative w.epsilon).val := by
        simp only [coordinateRepresentative, ha, hc, hn]
        simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      rwa [eqr] at hr
    obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp hr'
    have hh : (U.representative v.epsilon)⁻¹ * U.representative w.epsilon ∈
        A.unitSixthPowers := by
      refine ⟨⟨u, hu⟩, ?_⟩
      apply Subtype.ext
      exact he
    have hq : (QuotientGroup.mk (U.representative v.epsilon) : A.UnitQuotient) =
        QuotientGroup.mk (U.representative w.epsilon) := by
      apply Quotient.sound
      change QuotientGroup.leftRel A.unitSixthPowers _ _
      rwa [QuotientGroup.leftRel_apply]
    simpa only [U.represents] using hq
  cases v
  cases w
  cases he
  cases ha
  cases hc
  cases hn
  rfl

theorem exterior_ideal_of_exponents (A : SArithmeticData F) (f : ExteriorPrime A → ℕ)
    (hf : {p | f p ≠ 0}.Finite) :
    ∃ I : A.Exterior, ∀ p : ExteriorPrime A, idealPrimeExponent p.val.asIdeal I.val = f p := by
  let e := Finsupp.ofSupportFinite f hf
  refine ⟨(idealEquiv A).symm e, ?_⟩
  intro p
  exact congrArg (fun g : ExteriorPrime A →₀ ℕ => g p) ((idealEquiv A).apply_symm_apply e)

theorem squarefree_of_exponents_le_one (A : SArithmeticData F) (I : A.Exterior)
    (h : ∀ p : ExteriorPrime A, idealPrimeExponent p.val.asIdeal I.val ≤ 1) : Squarefree I.val := by
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors I.property.1,
    Multiset.nodup_iff_count_le_one]
  intro q
  by_cases hq : q ∈ UniqueFactorizationMonoid.normalizedFactors I.val
  · have hp := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
    let p : HeightOneSpectrum (𝓞 F) := ⟨q, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    exact h ⟨p, support_outside A I p (by
      simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hq)⟩
  · simp [Multiset.count_eq_zero_of_notMem hq]

private theorem supportedOn_of_exponents (A : SArithmeticData F) (I J : A.Exterior)
    (h : ∀ p : ExteriorPrime A, p.val ∉ support J.val → idealPrimeExponent p.val.asIdeal I.val = 0) :
    IdealSupportedOn I.val J.val := by
  intro q hq
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor q (Multiset.mem_toFinset.mp hq)
  let p : HeightOneSpectrum (𝓞 F) := ⟨q, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
  have hpm : p ∈ support I.val := by simpa only [support, Finset.mem_preimage] using hq
  have he : 0 < idealPrimeExponent p.asIdeal I.val := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)
  have hpm' : p ∈ support J.val := by
    by_contra hn
    have hz : idealPrimeExponent p.asIdeal I.val = 0 := h ⟨p, support_outside A I p hpm⟩ hn
    omega
  simpa only [support, Finset.mem_preimage] using hpm'

private theorem coprime_of_exponents (A : SArithmeticData F) (I J : A.Exterior)
    (h : ∀ p : ExteriorPrime A, p.val ∈ support J.val → idealPrimeExponent p.val.asIdeal I.val = 0) :
    I.val ⊔ J.val = ⊤ := by
  by_contra hn
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (I.val ⊔ J.val) hn
  have hMn : M ≠ ⊥ := by
    intro hh
    exact I.property.1 (bot_unique ((le_sup_left.trans hle).trans hh.le))
  let p : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, hMn⟩
  have hi : p ∈ support I.val := (mem_support_iff _ I.property.1 p).mpr (le_sup_left.trans hle)
  have hj : p ∈ support J.val := (mem_support_iff _ J.property.1 p).mpr (le_sup_right.trans hle)
  have hz : idealPrimeExponent p.asIdeal I.val = 0 := h ⟨p, support_outside A I p hi⟩ hj
  have he : 0 < idealPrimeExponent p.asIdeal I.val := by
    apply Multiset.count_pos.mpr
    simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hi
  omega

theorem ratio_mem_sunit (A : SArithmeticData F) (x y : Fˣ)
    (h : ∀ p : ExteriorPrime A, order p.val x = order p.val y) : x / y ∈ A.U := by
  intro p hp
  have ho : order p (x / y) = 0 := by rw [ord_div, h ⟨p, hp⟩, sub_self]
  have hv : p.valuation F ((x / y : Fˣ) : F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (x / y).ne_zero
  have hl : WithZero.log (p.valuation F ((x / y : Fˣ) : F)) = 0 := by
    simpa only [order, neg_eq_zero] using ho
  rw [← WithZero.exp_log hv, hl, WithZero.exp_zero]

private theorem exists_coordinate_of_matching_orders (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (x : Fˣ) (v : Coordinates A G m D b)
    (h : ∀ p : ExteriorPrime A, order p.val x =
      order p.val (coordinateRepresentative A G U m D b v)) :
    ∃ w : Coordinates A G m D b, coordinateFrequency A G U m D b w = QuotientGroup.mk x := by
  let y := coordinateRepresentative A G U m D b v
  let u : A.U := ⟨x / y, ratio_mem_sunit A x y h⟩
  let e : A.UnitQuotient := QuotientGroup.mk (u * U.representative v.epsilon)
  let w : Coordinates A G m D b := {v with epsilon := e}
  refine ⟨w, ?_⟩
  have he : (QuotientGroup.mk (U.representative e) : A.UnitQuotient) =
      QuotientGroup.mk (u * U.representative v.epsilon) := U.represents e
  have hr := Quotient.exact he
  change QuotientGroup.leftRel A.unitSixthPowers _ _ at hr
  rw [QuotientGroup.leftRel_apply] at hr
  obtain ⟨t, ht⟩ := hr
  have ht' : (U.representative e).val⁻¹ * (u.val * (U.representative v.epsilon).val) ∈
      ThetaReflectionData.rationalGamma A := by
    apply Subgroup.mem_map.mpr
    exact ⟨t.val, t.property, congrArg Subtype.val ht⟩
  apply Quotient.sound
  change QuotientGroup.leftRel (ThetaReflectionData.rationalGamma A)
    (coordinateRepresentative A G U m D b w) x
  rw [QuotientGroup.leftRel_apply]
  have hy : x = u.val * y := by simp [u]
  rw [hy]
  convert ht' using 1
  dsimp [w, y]
  simp [coordinateRepresentative, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

private theorem exists_coordinate_of_supported (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (ν : ThetaReflectionData.Frequency A) (hν : Supported A G m D b ν) :
    ∃ v : Coordinates A G m D b, coordinateFrequency A G U m D b v = ν := by
  obtain ⟨x, hx, hd, hf, ho⟩ := hν
  let ae : ExteriorPrime A → ℕ := fun p =>
    if p.val ∈ support b.f.val then (order p.val x + 2).toNat else 0
  let ce : ExteriorPrime A → ℕ := fun p =>
    if p.val ∈ support D.d.val ∨ p.val ∈ support b.f.val then 0 else (order p.val x % 3).toNat
  let ne : ExteriorPrime A → ℕ := fun p =>
    if p.val ∈ support D.d.val ∨ p.val ∈ support b.f.val then 0 else (order p.val x / 3).toNat
  have haF : {p | ae p ≠ 0}.Finite := by
    apply ((support b.f.val).finite_toSet.preimage (f := fun p : ExteriorPrime A => p.val)
      Subtype.val_injective.injOn).subset
    intro p hp
    by_contra hn
    have hn' : p.val ∉ support b.f.val := hn
    exact hp (by simp [ae, hn'])
  have hcF : {p | ce p ≠ 0}.Finite := by
    apply (finite_order_support A x).subset
    intro p hp hz
    exact hp (by simp [ce, hz])
  have hnF : {p | ne p ≠ 0}.Finite := by
    apply (finite_order_support A x).subset
    intro p hp hz
    exact hp (by simp [ne, hz])
  obtain ⟨a, ha⟩ := exterior_ideal_of_exponents A ae haF
  obtain ⟨c, hc⟩ := exterior_ideal_of_exponents A ce hcF
  obtain ⟨n, hn⟩ := exterior_ideal_of_exponents A ne hnF
  have has : IdealSupportedOn a.val b.f.val := by
    apply supportedOn_of_exponents A
    intro p hp
    rw [ha]
    simp [ae, hp]
  have hae : ∀ p ∈ support b.f.val,
      idealPrimeExponent p.asIdeal a.val % 3 = 0 ∨ idealPrimeExponent p.asIdeal a.val % 3 = 1 := by
    intro p hp
    let q : ExteriorPrime A := ⟨p, support_outside A b.f p hp⟩
    have he : idealPrimeExponent p.asIdeal a.val = (order p x + 2).toNat := by
      simpa [ae, q, hp] using ha q
    have hh := hf p hp
    rw [he]
    omega
  have hcs : Squarefree c.val := by
    apply squarefree_of_exponents_le_one A
    intro p
    rw [hc]
    dsimp [ce]
    split_ifs with hh
    · omega
    · push Not at hh
      have ht := ho p hh.1 hh.2
      omega
  have hcpd : c.val ⊔ D.d.val = ⊤ := by
    apply coprime_of_exponents A
    intro p hp; rw [hc]; simp [ce, hp]
  have hcpf : c.val ⊔ b.f.val = ⊤ := by
    apply coprime_of_exponents A
    intro p hp; rw [hc]; simp [ce, hp]
  have hnpd : n.val ⊔ D.d.val = ⊤ := by
    apply coprime_of_exponents A
    intro p hp; rw [hn]; simp [ne, hp]
  have hnpf : n.val ⊔ b.f.val = ⊤ := by
    apply coprime_of_exponents A
    intro p hp; rw [hn]; simp [ne, hp]
  have hcp : (c.val * n.val) ⊔ (D.d.val * b.f.val) = ⊤ := by
    have hcd : c.val ⊔ (D.d.val * b.f.val) = ⊤ := by
      rw [Ideal.sup_mul_eq_of_coprime_left hcpd, hcpf]
    have hnd : n.val ⊔ (D.d.val * b.f.val) = ⊤ := by
      rw [Ideal.sup_mul_eq_of_coprime_left hnpd, hnpf]
    rw [Ideal.mul_sup_eq_of_coprime_left hcd, hnd]
  let v : Coordinates A G m D b := ⟨1, a, c, n, has, hae, hcs, hcp⟩
  have hm : ∀ p : ExteriorPrime A, order p.val x =
      order p.val (coordinateRepresentative A G U m D b v) := by
    intro p
    by_cases hpd : p.val ∈ support D.d.val
    · rw [CanonicalCoefficientProof.order_coordinateRepresentative_of_mem_d A G U m D b v p hpd, hd p.val hpd]
    · by_cases hpf : p.val ∈ support b.f.val
      · have hv := CanonicalCoefficientProof.order_coordinateRepresentative_of_mem_f A G U m D b v p hpf
        change order p.val (coordinateRepresentative A G U m D b v) + 2 =
          (idealPrimeExponent p.val.asIdeal a.val : ℤ) at hv
        rw [ha] at hv
        have he : ae p = (order p.val x + 2).toNat := by simp [ae, hpf]
        rw [he] at hv
        have hh := hf p.val hpf
        omega
      · rw [CanonicalCoefficientProof.order_coordinateRepresentative_of_not_mem A G U m D b v p hpd hpf]
        change order p.val x = (idealPrimeExponent p.val.asIdeal c.val : ℤ) +
          3 * (idealPrimeExponent p.val.asIdeal n.val : ℤ)
        rw [hc, hn]
        have hec : ce p = (order p.val x % 3).toNat := by simp [ce, hpd, hpf]
        have hen : ne p = (order p.val x / 3).toNat := by simp [ne, hpd, hpf]
        rw [hec, hen]
        have hh := ho p hpd hpf
        omega
  obtain ⟨w, hw⟩ := exists_coordinate_of_matching_orders A G U m D b x v hm
  exact ⟨w, hw.trans hx⟩

private theorem supported_iff_existsUnique_of_exists (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (hex : ∀ ν, Supported A G m D b ν →
      ∃ v : Coordinates A G m D b, coordinateFrequency A G U m D b v = ν)
    (ν : ThetaReflectionData.Frequency A) :
    Supported A G m D b ν ↔
      ∃! v : Coordinates A G m D b, coordinateFrequency A G U m D b v = ν := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := hex ν h
    exact ⟨v, hv, fun w hw => coordinateFrequency_injective A G U m D b (hw.trans hv.symm)⟩
  · rintro ⟨v, hv, _⟩
    rw [← hv]
    exact CanonicalCoefficientProof.coordinateFrequency_supported A G U m D b v

end CanonicalCoordinateProof

theorem coordinates_unique (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (ν : ThetaReflectionData.Frequency A) :
    Supported A G m D b ν ↔
      ∃! v : Coordinates A G m D b, coordinateFrequency A G U m D b v = ν := by
  exact CanonicalCoordinateProof.supported_iff_existsUnique_of_exists A G U m D b
    (CanonicalCoordinateProof.exists_coordinate_of_supported A G U m D b) ν

end
end DedekindZetaZeroFree.ThetaBranch

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.QuadraticPhaseSeparation
section






namespace DedekindZetaZeroFree.ThetaPhaseSeparation
noncomputable section
open scoped NumberField BigOperators Classical
open IsDedekindDomain UniqueFactorizationMonoid ThetaBranch

variable {F : Type} [Field F] [NumberField F]

structure Frozen (A : SArithmeticData F) where
  h : A.Exterior
  powerful : Powerful h.val
  f : A.Exterior
  f_squarefree : Squarefree f.val
  f_divides_radical : f.val ∣ idealRadical h.val
  mandatory : ∀ p ∈ support h.val,
    idealPrimeExponent p.asIdeal h.val % 6 ≠ 0 → p ∈ support f.val
  a : A.Exterior
  a_supported : IdealSupportedOn a.val f.val
  a_exponents : ∀ p ∈ support f.val,
    idealPrimeExponent p.asIdeal a.val % 3 = 0 ∨
      idealPrimeExponent p.asIdeal a.val % 3 = 1
  n : A.Exterior
  n_f_coprime : n.val ⊔ f.val = ⊤
  epsilon : A.UnitQuotient

def powerfulIndex (A : SArithmeticData F) (T : Frozen A)
    (p : HeightOneSpectrum (𝓞 F)) : Fin 6 :=
  ⟨idealPrimeExponent p.asIdeal T.h.val % 6, Nat.mod_lt _ (by decide)⟩

 theorem order_mul (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) :
  order p (x*y) = order p x + order p y := by
  have hx : p.valuation F (x : F) ≠ 0 := (map_ne_zero (p.valuation F)).mpr x.ne_zero
  have hy : p.valuation F (y : F) ≠ 0 := (map_ne_zero (p.valuation F)).mpr y.ne_zero
  simp only [order, Units.val_mul, map_mul, WithZero.log_mul hx hy]
  omega
 theorem order_U (A : SArithmeticData F) (u : A.U)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p ∉ A.Sf) : order p u.val = 0 := by
  have hv : p.valuation F (u.val : F) = 1 := u.property p hp
  simp only [order, hv, WithZero.log_one, neg_zero]
 theorem exp_zero (p : HeightOneSpectrum (𝓞 F)) (I J : Ideal (𝓞 F))
    (hp : p ∈ support I) (hIJ : I ⊔ J = ⊤) : idealPrimeExponent p.asIdeal J = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro hj
  have hi : p.asIdeal ∈ normalizedFactors I := by
    have hh : p.asIdeal ∈ (normalizedFactors I).toFinset := by
      change p.asIdeal ∈ idealPrimeSupport I
      exact Finset.mem_preimage.mp hp
    exact Multiset.mem_toFinset.mp hh
  have hI : I ≤ p.asIdeal := Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hi)
  have hJ : J ≤ p.asIdeal := Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hj)
  have : (⊤ : Ideal (𝓞 F)) ≤ p.asIdeal := by rw [← hIJ]; exact sup_le hI hJ
  exact p.isPrime.ne_top (top_le_iff.mp this)

def freeze (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) : Frozen A := by
  refine {
    h := D.h
    powerful := D.powerful
    f := b.f
    f_squarefree := b.squarefree
    f_divides_radical := b.divides_radical
    mandatory := ?_
    a := v.a
    a_supported := v.a_supported
    a_exponents := v.a_exponents
    n := v.n
    n_f_coprime := ?_
    epsilon := v.epsilon }
  · intro p hp hn
    apply b.mandatory p hp
    have he : order p (ThetaReflectionData.rowUnit A m) =
        (idealPrimeExponent p.asIdeal D.h.val : ℤ) := by
      rw [D.row_eq, order_mul, order_U A D.epsilon p (support_outside A D.h p hp), zero_add]
      rw [generator_order A G D.rowIdeal ⟨p, support_outside A D.h p hp⟩]
      rw [D.factorization]
      simp only [idealPrimeExponent, normalizedFactors_mul D.h.property.1 D.d.property.1,
        Multiset.count_add]
      rw [show (normalizedFactors D.d.val).count p.asIdeal = 0 from exp_zero p D.h.val D.d.val hp D.coprime]
      simp
    intro hz
    have hz' := congrArg Fin.val hz
    simp only [rowIndex, Fin.val_zero, he, Int.natCast_mod, Int.toNat_natCast] at hz'
    exact hn hz'
  · have hle : v.c.val * v.n.val ⊔ D.d.val * b.f.val ≤ v.n.val ⊔ b.f.val :=
      sup_le_sup Ideal.mul_le_right Ideal.mul_le_right
    exact top_le_iff.mp (v.coprime.ge.trans hle)

def idealSymbol (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (x : Fˣ) : ℂ :=
  ∏ p : {p // p ∈ support I.val}, symbol A σ (supportPrime A I p) x

def SquarefreeGeneratorReciprocity (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) : Prop :=
  ∀ d c : A.Exterior, Squarefree d.val → Squarefree c.val → d.val ⊔ c.val = ⊤ →
    idealSymbol A σ d (G.generator c) = idealSymbol A σ c (G.generator d)

def quadraticPairing (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (d c : A.Exterior) : ℂ :=
  if d.val ⊔ c.val = ⊤ then idealSymbol A σ d (G.generator c) ^ 3 else 0

def mixedPhase (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (d c : A.Exterior) : ℂ :=
  idealSymbol A σ d (G.generator c) *
    idealSymbol A σ c (G.generator d) ^ (-4 : ℤ)

def primePairPhase (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (d c : A.Exterior) : ℂ :=
  ∏ p : {p // p ∈ support d.val},
    ∏ q : {q // q ∈ support c.val},
      symbol A σ (supportPrime A d p) (G.generator (primeIdeal A (supportPrime A c q))) *
      symbol A σ (supportPrime A c q) (G.generator (primeIdeal A (supportPrime A d p))) ^
        (-4 : ℤ)

private theorem symbol_six (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x : Fˣ) (hx : order p.val x = 0) :
    symbol A σ p x ^ 6 = 1 := by
  have ht : unitResidue p.val x ≠ 0 := unitResidue_ne_zero p.val x hx
  let t := (isUnit_iff_ne_zero.mpr ht).unit
  have hχ : (residueCharacter A σ p) ^ 6 = 1 := by
    have ho := DHCubic.orderOf_normalizedSextic_complex F A p.val p.property σ _
      (DHCubic.existsUnique_normalizedSextic F A p.val p.property).exists.choose_spec
    have hh := pow_orderOf_eq_one (residueCharacter A σ p)
    rw [show orderOf (residueCharacter A σ p) = 6 from ho] at hh
    exact hh
  have hh := congrArg (fun χ : MulChar (DHCubic.Residue F p.val) ℂ => χ t.val) hχ
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hh
  simpa [symbol, t] using hh
theorem idealSymbol_pow_six_of_coprime (A : SArithmeticData F) (G : AllowedRecipe A) (σ : F →+* ℂ)
    (d c : A.Exterior) (hdc : d.val ⊔ c.val = ⊤) :
    idealSymbol A σ d (G.generator c) ^ 6 = 1 := by
  unfold idealSymbol
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro p _
  apply symbol_six A σ _ _
  rw [generator_order A G c (supportPrime A d p)]
  change (idealPrimeExponent p.val.asIdeal c.val : ℤ) = 0
  apply Int.natCast_eq_zero.mpr
  apply Multiset.count_eq_zero.mpr
  intro hj
  have hi : p.val.asIdeal ∈ normalizedFactors d.val := by
    have hh : p.val.asIdeal ∈ (normalizedFactors d.val).toFinset := by
      change p.val.asIdeal ∈ idealPrimeSupport d.val
      exact Finset.mem_preimage.mp p.property
    exact Multiset.mem_toFinset.mp hh
  have hI : d.val ≤ p.val.asIdeal := Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hi)
  have hJ : c.val ≤ p.val.asIdeal := Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hj)
  have : (⊤ : Ideal (𝓞 F)) ≤ p.val.asIdeal := by
    calc ⊤ = d.val ⊔ c.val := hdc.symm
         _ ≤ p.val.asIdeal := sup_le hI hJ
  exact p.val.isPrime.ne_top (top_le_iff.mp this)

theorem mixedPhase_eq_quadraticPairing_squarefree (A : SArithmeticData F) (G : AllowedRecipe A) (σ : F →+* ℂ)
    (hrec : SquarefreeGeneratorReciprocity A G σ) (d c : A.Exterior)
    (hd : Squarefree d.val) (hc : Squarefree c.val) (hdc : d.val ⊔ c.val = ⊤) :
    mixedPhase A G σ d c = quadraticPairing A G σ d c := by
  have h6 := idealSymbol_pow_six_of_coprime A G σ d c hdc
  have hrec' := hrec d c hd hc hdc
  simp only [mixedPhase, quadraticPairing, if_pos hdc, ← hrec']
  have hx : idealSymbol A σ d (G.generator c) ≠ 0 := by
    intro h
    simpa only [h, zero_pow (by decide : 6 ≠ 0), zero_ne_one] using h6
  simp only [zpow_neg, zpow_ofNat]
  apply (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 4 hx)).mpr
  have hh : idealSymbol A σ d (G.generator c) ^ 3 * idealSymbol A σ d (G.generator c) ^ 4 =
      idealSymbol A σ d (G.generator c) := by
    calc _ = idealSymbol A σ d (G.generator c) * idealSymbol A σ d (G.generator c) ^ 6 := by ring
         _ = _ := by rw [h6, mul_one]
  exact hh.symm

private theorem order_inv (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) : order p x⁻¹ = - order p x := by
  simp only [order, Units.val_inv_eq_inv_val, map_inv₀, WithZero.log_inv]
private theorem separation_order_mul (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ) : order p (x*y) = order p x + order p y := by
  simp only [order, Units.val_mul, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero) ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]
theorem allowed_class_cocycle (A : SArithmeticData F) (G : AllowedRecipe A) (x y : Fˣ)
    (hx : ThetaReflectionData.rationalClass A x ∈ G.B)
    (hy : ThetaReflectionData.rationalClass A y ∈ G.B)
    (hord : ∀ p : ExteriorPrime A, order p.val x = order p.val y) :
    x / y ∈ ThetaReflectionData.rationalGamma A := by
  have hu : x / y ∈ A.U := by
    intro p hp
    have ho : order p (x/y) = 0 := by
      rw [div_eq_mul_inv, separation_order_mul, order_inv, hord ⟨p, hp⟩, add_neg_cancel]
    have hl : WithZero.log (p.valuation F ((x/y : Fˣ) : F)) = 0 := by
      change -(WithZero.log (p.valuation F ((x/y : Fˣ) : F))) = 0 at ho
      exact neg_eq_zero.mp ho
    have hn : p.valuation F ((x/y : Fˣ) : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (x/y).ne_zero
    calc p.valuation F ((x/y : Fˣ) : F) = WithZero.exp (WithZero.log (p.valuation F ((x/y : Fˣ) : F))) := (WithZero.exp_log hn).symm
         _ = 1 := by rw [hl, WithZero.exp_zero]
  have hB : ThetaReflectionData.rationalClass A (x/y) ∈ G.B := by
    rw [map_div]
    exact G.B.div_mem hx hy
  have hE : ThetaReflectionData.rationalClass A (x/y) ∈ A.E := by
    exact ⟨A.diagonal (x/y), ⟨x/y, hu, rfl⟩, rfl⟩
  have hk : x/y ∈ (ThetaReflectionData.rationalClass A).ker := by
    change ThetaReflectionData.rationalClass A (x/y) = 1
    apply Subgroup.mem_bot.mp
    rw [← G.complement.disjoint.eq_bot]
    exact ⟨hE, hB⟩
  rw [← G.unit_kernel]
  exact ⟨hu, hk⟩
private theorem order_prod {ι : Type*} (s : Finset ι) (f : ι → Fˣ) (p : HeightOneSpectrum (𝓞 F)) : order p (∏ i ∈ s, f i) = ∑ i ∈ s, order p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [order]
  | @insert a s ha ih => simp only [Finset.prod_insert ha, Finset.sum_insert ha, separation_order_mul, ih]
private theorem sf_exponent (A : SArithmeticData F) (c : A.Exterior) (hc : Squarefree c.val) (p : HeightOneSpectrum (𝓞 F)) :
    idealPrimeExponent p.asIdeal c.val = if p ∈ support c.val then 1 else 0 := by
  have hn := (squarefree_iff_nodup_normalizedFactors c.property.1).mp hc
  unfold idealPrimeExponent
  by_cases hp : p ∈ support c.val
  · rw [if_pos hp]
    apply Multiset.count_eq_one_of_mem hn
    have h : p.asIdeal ∈ (normalizedFactors c.val).toFinset := Finset.mem_preimage.mp hp
    exact Multiset.mem_toFinset.mp h
  · rw [if_neg hp]
    apply Multiset.count_eq_zero.mpr
    intro h
    apply hp
    exact Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr h)
private theorem prime_generators_order (A : SArithmeticData F) (G : AllowedRecipe A) (c : A.Exterior) (hc : Squarefree c.val) (p : ExteriorPrime A) :
    order p.val (∏ q : {q // q ∈ support c.val}, G.generator (primeIdeal A (supportPrime A c q))) = order p.val (G.generator c) := by
  rw [order_prod, generator_order A G c p]
  simp_rw [generator_order A G]
  change (∑ q : {q // q ∈ support c.val},
    (idealPrimeExponent p.val.asIdeal q.val.asIdeal : ℤ)) =
    (idealPrimeExponent p.val.asIdeal c.val : ℤ)
  rw [sf_exponent A c hc p.val]
  have hexp (q : HeightOneSpectrum (𝓞 F)) : idealPrimeExponent p.val.asIdeal q.asIdeal = if p.val = q then 1 else 0 := by
    simp only [idealPrimeExponent, normalizedFactors_irreducible q.irreducible, Multiset.count_singleton,
      normalize_eq]
    have hh : (p.val.asIdeal = q.asIdeal) ↔ p.val = q := ⟨fun h => HeightOneSpectrum.asIdeal_injective h, fun h => congrArg HeightOneSpectrum.asIdeal h⟩
    simp only [hh]
  simp_rw [hexp]
  simp only [apply_ite (fun n : ℕ => (n : ℤ)), Int.natCast_one, Int.natCast_zero]
  by_cases hp : p.val ∈ support c.val
  · rw [if_pos hp]
    have heq : (fun q : {q // q ∈ support c.val} => if p.val = q.val then (1 : ℤ) else 0) =
        (fun q => if (⟨p.val, hp⟩ : {q // q ∈ support c.val}) = q then (1 : ℤ) else 0) := by
      funext q
      simp only [Subtype.ext_iff]
    rw [heq]
    simp
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg (by intro he; exact hp (he ▸ q.property))]
theorem prime_generators_cocycle (A : SArithmeticData F) (G : AllowedRecipe A) (c : A.Exterior) (hc : Squarefree c.val) :
    (∏ q : {q // q ∈ support c.val}, G.generator (primeIdeal A (supportPrime A c q))) / G.generator c ∈ ThetaReflectionData.rationalGamma A := by
  apply allowed_class_cocycle A G
  · rw [map_prod]
    exact @Subgroup.prod_mem A.V _ G.B {q // q ∈ support c.val} Finset.univ
      (fun q => ThetaReflectionData.rationalClass A (G.generator (primeIdeal A (supportPrime A c q))))
      (fun q _ => G.allowed (primeIdeal A (supportPrime A c q)))
  · exact G.allowed c
  · exact prime_generators_order A G c hc

private theorem residue_spec (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ)
    (hx : order p x = 0) : IsUnitResidue p x (unitResidue p x) := by
  simpa only [unitResidue, dif_pos hx] using
    (existsUnique_unitResidue p x hx).exists.choose_spec

private theorem residue_mul (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ)
    (hx : order p x = 0) (hy : order p y = 0) :
    unitResidue p (x*y) = unitResidue p x * unitResidue p y := by
  have hxy : order p (x*y) = 0 := by rw [order_mul, hx, hy, add_zero]
  apply ((existsUnique_unitResidue p (x*y) hxy).unique (residue_spec p (x*y) hxy) ?_)
  obtain ⟨a,b,ha,hb,he,ht⟩ := residue_spec p x hx
  obtain ⟨c,d,hc,hd,hf,hu⟩ := residue_spec p y hy
  refine ⟨a*c,b*d, p.isPrime.mul_notMem ha hc, p.isPrime.mul_notMem hb hd, ?_, ?_⟩
  · simp only [Units.val_mul, he, hf, map_mul]
    ring
  · simp only [ht, hu, map_mul]
    ring

private theorem symbol_mul_units (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x y : Fˣ) (hx : order p.val x = 0) (hy : order p.val y = 0) :
    symbol A σ p (x*y) = symbol A σ p x * symbol A σ p y := by
  simp only [symbol, residue_mul p.val x y hx hy, map_mul]

private theorem symbol_one (A : SArithmeticData F) (σ : F →+* ℂ) (p : ExteriorPrime A) :
    symbol A σ p 1 = 1 := by
  have h : unitResidue p.val 1 = 1 := by
    apply (existsUnique_unitResidue p.val 1 (by simp [order])).unique
      (residue_spec p.val 1 (by simp [order]))
    exact ⟨1,1, p.val.isPrime.one_notMem, p.val.isPrime.one_notMem, by simp, by simp⟩
  simp only [symbol, h, map_one]

private theorem order_pow (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) (n : ℕ) :
    order p (x^n) = n * order p x := by
  induction n with
  | zero => simp [order]
  | succ n ih => rw [pow_succ, order_mul, ih]; push_cast; ring

private theorem symbol_pow_units (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x : Fˣ) (hx : order p.val x = 0) (n : ℕ) :
    symbol A σ p (x^n) = symbol A σ p x ^ n := by
  induction n with
  | zero => simp [symbol_one]
  | succ n ih => rw [pow_succ, symbol_mul_units A σ p _ _ (by rw [order_pow, hx, mul_zero]) hx, ih, pow_succ]

private theorem symbol_eq_of_gamma (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x y : Fˣ) (hy : order p.val y = 0)
    (h : x/y ∈ ThetaReflectionData.rationalGamma A) : symbol A σ p x = symbol A σ p y := by
  obtain ⟨u,hu,he⟩ := h
  change u^6 = x/y at he
  have ho := order_U A ⟨u,hu⟩ p.val p.property
  have hx : x = u^6*y := by rw [he, div_mul_cancel]
  rw [hx, symbol_mul_units A σ p _ _ (by rw [order_pow, ho, mul_zero]) hy,
    symbol_pow_units A σ p u ho, symbol_six A σ p u ho, one_mul]

private theorem symbol_prod_units (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) {ι : Type*} (s : Finset ι) (f : ι → Fˣ)
    (hf : ∀ i ∈ s, order p.val (f i) = 0) :
    symbol A σ p (∏ i ∈ s, f i) = ∏ i ∈ s, symbol A σ p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [symbol_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      symbol_mul_units A σ p _ _ (hf a (Finset.mem_insert_self _ _))
        (by rw [order_prod]; exact Finset.sum_eq_zero (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem symbol_prime_product (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (d c : A.Exterior) (hc : Squarefree c.val)
    (hdc : d.val ⊔ c.val = ⊤) (p : {p // p ∈ support d.val}) :
    (∏ q : {q // q ∈ support c.val},
      symbol A σ (supportPrime A d p) (G.generator (primeIdeal A (supportPrime A c q)))) =
    symbol A σ (supportPrime A d p) (G.generator c) := by
  have ho : order (supportPrime A d p).val (G.generator c) = 0 := by
    rw [generator_order A G c (supportPrime A d p)]
    exact_mod_cast exp_zero p.val d.val c.val p.property hdc
  rw [← symbol_prod_units A σ (supportPrime A d p) Finset.univ _ (by
    intro q _
    rw [generator_order A G]
    change (idealPrimeExponent p.val.asIdeal q.val.asIdeal : ℤ) = 0
    have hq : q.val.asIdeal ∣ c.val := dvd_of_mem_normalizedFactors
      (Multiset.mem_toFinset.mp (Finset.mem_preimage.mp q.property))
    have hcop : d.val ⊔ q.val.asIdeal = ⊤ := top_le_iff.mp
      (hdc.ge.trans (sup_le_sup_left (Ideal.dvd_iff_le.mp hq) _))
    exact_mod_cast exp_zero p.val d.val q.val.asIdeal p.property hcop)]
  exact symbol_eq_of_gamma A σ _ _ _ ho (prime_generators_cocycle A G c hc)

theorem mixed_phase_exact_squarefree (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (hrec : SquarefreeGeneratorReciprocity A G σ)
    (d c : A.Exterior) (hd : Squarefree d.val) (hc : Squarefree c.val)
    (hdc : d.val ⊔ c.val = ⊤) :
    primePairPhase A G σ d c = mixedPhase A G σ d c ∧
    mixedPhase A G σ d c = quadraticPairing A G σ d c := by
  refine ⟨?_, mixedPhase_eq_quadraticPairing_squarefree A G σ hrec d c hd hc hdc⟩
  unfold primePairPhase mixedPhase idealSymbol
  simp_rw [Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro p _
    exact symbol_prime_product A G σ d c hc hdc p
  · rw [Finset.prod_comm]
    simp_rw [Finset.prod_zpow]
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    exact symbol_prime_product A G σ c d hd (by simpa [sup_comm] using hdc) q

def frozenArgument (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (T : Frozen A) (p : ExteriorPrime A) : Fˣ :=
  (U.representative T.epsilon).val *
    (G.generator T.a / G.generator (primeIdeal A p) ^
      idealPrimeExponent p.val.asIdeal T.a.val) *
    G.generator T.n ^ 3 * (G.generator T.f / G.generator (primeIdeal A p)) ^ (-2 : ℤ)

def omega (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (T : Frozen A) : ℂ :=
  (∏ p ∈ support T.h.val \ support T.f.val, (1 - (idealNorm p.asIdeal : ℂ)⁻¹)) *
    (L ((U.representative T.epsilon).val * G.generator T.a * G.generator T.n ^ 3 *
      G.generator T.f ^ (-2 : ℤ)))⁻¹ *
    (∏ p : {p // p ∈ support T.f.val},
      scalar A σ ψ (supportPrime A T.f p) (powerfulIndex A T p.val)
        (idealPrimeExponent p.val.asIdeal T.a.val) *
      symbol A σ (supportPrime A T.f p) (frozenArgument A G U T (supportPrime A T.f p)) ^
        phaseExponent (powerfulIndex A T p.val) (idealPrimeExponent p.val.asIdeal T.a.val))

def rho (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (T : Frozen A) (d : A.Exterior) : ℂ :=
  L (G.generator d) ^ 2 *
    (∏ p : {p // p ∈ support d.val},
      omegaScalar A σ ψ (supportPrime A d p) *
      symbol A σ (supportPrime A d p)
        ((U.representative T.epsilon).val * G.generator T.a * G.generator T.n ^ 3 *
          (G.generator d / G.generator (primeIdeal A (supportPrime A d p))) ^ (-2 : ℤ) *
          G.generator T.f ^ (-2 : ℤ))) *
    (∏ p : {p // p ∈ support T.f.val},
      symbol A σ (supportPrime A T.f p) (G.generator d) ^
        (-2 * (phaseExponent (powerfulIndex A T p.val)
          (idealPrimeExponent p.val.asIdeal T.a.val) : ℤ)))

def lambda (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (T : Frozen A) (c : A.Exterior) : ℂ :=
  (L (G.generator c))⁻¹ *
    (∏ p : {p // p ∈ support T.f.val},
      symbol A σ (supportPrime A T.f p) (G.generator c) ^
        phaseExponent (powerfulIndex A T p.val) (idealPrimeExponent p.val.asIdeal T.a.val)) *
    (∏ q : {q // q ∈ support c.val},
      gaussTwo A σ ψ (supportPrime A c q) *
      symbol A σ (supportPrime A c q)
        ((U.representative T.epsilon).val * G.generator T.a *
          (G.generator c / G.generator (primeIdeal A (supportPrime A c q))) *
          G.generator T.f ^ (-2 : ℤ)) ^ 2)

def rowMask (A : SArithmeticData F) (T : Frozen A) (d : A.Exterior) : ℂ :=
  if d.val ⊔ (T.h.val * T.n.val) = ⊤ then 1 else 0

def columnMask (A : SArithmeticData F) (T : Frozen A) (c : A.Exterior) : ℂ :=
  if c.val ⊔ T.f.val = ⊤ then 1 else 0

def separatedCoefficient (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (T : Frozen A) (d c : A.Exterior) : ℂ :=
  rowMask A T d * columnMask A T c * omega A G U σ ψ L T *
    rho A G U σ ψ L T d * lambda A G U σ ψ L T c * quadraticPairing A G σ d c /
      ((Real.sqrt (A.exteriorNorm c) : ℂ) * (A.exteriorNorm T.n : ℂ))

def omegaMajorant (A : SArithmeticData F) (T : Frozen A) : ℝ :=
  ∏ p ∈ support T.f.val, betaLocal (idealNorm p.asIdeal)
    (idealPrimeExponent p.asIdeal T.a.val)

private theorem red_sextic_primitive (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    IsPrimitiveRoot (Ideal.Quotient.mk v.asIdeal (A.primitive_zeta12.toInteger ^ 2)) 6 := by
  let r := Ideal.Quotient.mk v.asIdeal
  let z := A.primitive_zeta12.toInteger ^ 2
  have hp : IsPrimitiveRoot z 6 := A.primitive_zeta12.toInteger_isPrimitiveRoot.pow
    (by decide) (by decide : 12 = 2 * 6)
  have h6 : (6 : DHCubic.Residue F v) ≠ 0 := by
    intro h
    apply hv
    apply A.above_six v
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_ofNat] using h)
  have h2 : (2 : DHCubic.Residue F v) ≠ 0 := by
    intro h
    apply h6
    linear_combination 3 * h
  have h3 : (3 : DHCubic.Residue F v) ≠ 0 := by
    intro h
    apply h6
    linear_combination 2 * h
  have hc : z ^ 3 = -1 := (hp.pow (by decide) (by decide : 6 = 3 * 2)).eq_neg_one_of_two_right
  have hr3 : IsPrimitiveRoot ((r z) ^ 3) 2 := by
    rw [← map_pow, hc, map_neg, map_one]
    apply (IsPrimitiveRoot.iff (by decide : 0 < 2)).mpr
    refine ⟨by simp, ?_⟩
    intro l hl hlt
    have : l = 1 := by omega
    subst l
    intro h
    apply h2
    simp only [pow_one] at h
    linear_combination -h
  have hr2 : IsPrimitiveRoot ((r z) ^ 2) 3 := by
    have hp2 := hp.pow (by decide) (by decide : 6 = 2 * 3)
    have hpow : ((r z) ^ 2) ^ 3 = 1 := by rw [← map_pow, ← map_pow, hp2.pow_eq_one, map_one]
    have hne : (r z) ^ 2 ≠ 1 := by
      intro h
      have hg := congrArg r (hp2.geom_sum_eq_zero (by decide : 1 < 3))
      simp [Finset.sum_range_succ, map_add, map_pow, h] at hg
      exact h3 (by linear_combination hg)
    exact isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 3)
      ((Polynomial.mem_nthRootsFinset (by decide : 0 < 3) 1).mpr hpow) hne
  apply (IsPrimitiveRoot.iff_def _ _).mpr
  refine ⟨by rw [← map_pow, hp.pow_eq_one, map_one], ?_⟩
  intro l hl
  have hd2 : 2 ∣ l := hr3.dvd_of_pow_eq_one l (by rw [pow_right_comm, hl, one_pow])
  have hd3 : 3 ∣ l := hr2.dvd_of_pow_eq_one l (by rw [pow_right_comm, hl, one_pow])
  exact Nat.lcm_dvd hd2 hd3

private theorem residue_six_dvd (A : SArithmeticData F) (p : ExteriorPrime A) :
    6 ∣ Fintype.card (DHCubic.Residue F p.val) - 1 := by
  have hp := red_sextic_primitive F A p.val p.property
  exact hp.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _ (hp.ne_zero (by decide)))

private theorem residue_coprime (A : SArithmeticData F) (p : ExteriorPrime A) :
    Nat.Coprime (Fintype.card (DHCubic.Residue F p.val)) 6 := by
  obtain ⟨n, hn⟩ := residue_six_dvd A p
  have hc := Fintype.one_lt_card (α := DHCubic.Residue F p.val)
  have he : Fintype.card (DHCubic.Residue F p.val) = 6*n + 1 := by omega
  rw [he, Nat.coprime_comm]
  simp

set_option maxHeartbeats 800000 in
private theorem residue_order (A : SArithmeticData F) (σ : F →+* ℂ) (p : ExteriorPrime A) :
    orderOf (residueCharacter A σ p) = 6 := by
  let χ := (DHCubic.existsUnique_normalizedSextic F A p.val p.property).exists.choose
  have hn : DHCubic.IsNormalizedSextic F A p.val χ :=
    (DHCubic.existsUnique_normalizedSextic F A p.val p.property).exists.choose_spec
  have h6 : χ ^ 6 = 1 := by
    apply MulChar.ext
    intro x
    obtain ⟨⟨j, hj, he⟩, _⟩ := hn x x.ne_zero
    rw [χ.pow_apply_coe, he, ← pow_mul]
    have he' : 2*j*6 = 12*j := by ring
    rw [he', pow_mul, A.primitive_zeta12.toInteger_isPrimitiveRoot.pow_eq_one, one_pow]
    simp
  have hleft : orderOf χ ∣ 6 := orderOf_dvd_iff_pow_eq_one.mpr h6
  have hright : 6 ∣ orderOf χ := by
    let n := (Fintype.card (DHCubic.Residue F p.val) - 1) / 6
    have hn6 : n * 6 = Fintype.card (DHCubic.Residue F p.val) - 1 :=
      Nat.div_mul_cancel (residue_six_dvd A p)
    have hn0 : 0 < n := by
      have hc := Fintype.one_lt_card (α := DHCubic.Residue F p.val)
      omega
    have hpow : ∀ x : (DHCubic.Residue F p.val)ˣ, x ^ (n * orderOf χ) = 1 := by
      intro x
      apply Units.ext
      have hc : χ x ^ orderOf χ = 1 := by
        simpa only [χ.pow_apply_coe, MulChar.one_apply_coe] using
          congrArg (fun f : MulChar (DHCubic.Residue F p.val) (𝓞 F) => f x) (pow_orderOf_eq_one χ)
      have hr := congrArg (Ideal.Quotient.mk p.val.asIdeal) hc
      rw [map_pow, map_one, (hn x x.ne_zero).2, ← pow_mul] at hr
      exact hr
    have hd := (FiniteField.forall_pow_eq_one_iff (DHCubic.Residue F p.val) _).mp hpow
    rw [← hn6] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hn0 hd
  have hc : orderOf χ = 6 := Nat.dvd_antisymm hleft hright
  have hi : Function.Injective (σ.comp (algebraMap (𝓞 F) F)) :=
    σ.injective.comp NumberField.RingOfIntegers.coe_injective
  exact (orderOf_injective (MulChar.ringHomCompHom (σ.comp (algebraMap (𝓞 F) F)))
    (MulChar.injective_ringHomComp hi) χ).trans hc

private theorem symbol_norm_le (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x : Fˣ) : ‖symbol A σ p x‖ ≤ 1 := by
  unfold symbol
  by_cases hx : unitResidue p.val x = 0
  · simpa [hx, MulChar.map_zero] using (show (0 : ℝ) ≤ 1 by norm_num)
  · let u := (isUnit_iff_ne_zero.mpr hx).unit
    have h := Complex.norm_eq_one_of_mem_rootsOfUnity
      ((residueCharacter A σ p).apply_mem_rootsOfUnity u)
    exact le_of_eq (by simpa [MulChar.coe_equivToUnitHom, u] using h)

private theorem symbol_zpow_norm_le (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x : Fˣ) (z : ℤ) : ‖symbol A σ p x ^ z‖ ≤ 1 := by
  by_cases hx : symbol A σ p x = 0
  · rw [hx]
    by_cases hz : z = 0
    · simp [hz]
    · simp only [zero_zpow _ hz, norm_zero]; norm_num
  · have hr : unitResidue p.val x ≠ 0 := by
      intro h; apply hx; simp [symbol, h, MulChar.map_zero]
    let u := (isUnit_iff_ne_zero.mpr hr).unit
    have h := Complex.norm_eq_one_of_mem_rootsOfUnity
      ((residueCharacter A σ p).apply_mem_rootsOfUnity u)
    have hn : ‖symbol A σ p x‖ = 1 := by
      simpa [symbol, MulChar.coe_equivToUnitHom, u] using h
    simp [norm_zpow, hn]

private theorem gauss_norm {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card k : ℝ) := by
  have h := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← star_gaussSum_eq] at h
  have hn := congrArg norm h
  rw [norm_mul, norm_star, Complex.norm_natCast] at hn
  nlinarith [Real.sq_sqrt (show 0 ≤ (Fintype.card k : ℝ) by positivity),
    norm_nonneg (gaussSum χ ψ), Real.sqrt_nonneg (Fintype.card k : ℝ)]

theorem norm_gaussTwo (A : SArithmeticData F) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p, (ψ p).IsPrimitive) (p : ExteriorPrime A) :
    ‖gaussTwo A σ ψ p‖ = 1 := by
  have hn : (residueCharacter A σ p) ^ 2 ≠ 1 :=
    pow_ne_one_of_lt_orderOf (by norm_num) (by rw [residue_order]; norm_num)
  have hpos : 0 < Real.sqrt (Fintype.card (DHCubic.Residue F p.val) : ℝ) :=
    Real.sqrt_pos.mpr (by positivity)
  simp only [gaussTwo, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), gauss_norm _ _ hn (hψ p)]
  exact inv_mul_cancel₀ hpos.ne'

private theorem digit_scalar_norm_le {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (hχ : orderOf χ = 6)
    (hψ : ψ.IsPrimitive) (hQ : Nat.Coprime (Fintype.card k) 6)
    (j : Fin 6) (e : ℕ) :
    ‖sexticReflectedNonzeroDigits χ ψ j (e : ℤ) 1‖ ≤ betaLocal (Fintype.card k) e := by
  by_cases he : e = 0
  · subst e
    norm_num only [Nat.cast_zero, Int.cast_zero]
    rw [sexticReflectedNonzeroDigits_depth_zero χ ψ hχ hψ hQ _ _ one_ne_zero]
    simpa [betaLocal_zero] using sexticReflectedDepthZeroScalar_norm_le χ ψ hχ hψ hQ j
  have he0 : (0 : ℤ) < e := by omega
  have hQ2 : (2 : ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.one_lt_card
  have hQ0 : (0 : ℝ) < Fintype.card k := by positivity
  by_cases hj : j.val = 4
  · have hj' : j = 4 := Fin.ext hj
    subst j
    rw [sexticReflectedNonzeroDigits_positive χ ψ hχ hψ hQ _ he0 _ one_ne_zero]
    simp only [map_one, one_zpow, mul_one, norm_div, norm_mul,
      sexticMaskGaussSum_norm χ ψ hχ hψ hQ 4 (by norm_num)]
    have hsub : ‖(Fintype.card k : ℂ) - 1‖ = (Fintype.card k : ℝ) - 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hsub]
    have hg : ‖gaussSum (χ ^ 2) ψ‖ = Real.sqrt (Fintype.card k : ℝ) :=
      gauss_norm _ _ (pow_ne_one_of_lt_orderOf (by norm_num) (by rw [hχ]; norm_num)) hψ
    have hp : ‖(Fintype.card k : ℂ) ^ (-((e : ℤ) / 3))‖ =
        (Fintype.card k : ℝ).rpow (-(e / 3 : ℕ) : ℝ) := by
      rw [norm_zpow, Complex.norm_natCast, ← Real.rpow_intCast]
      congr 1
      have hm : ((e : ℤ) / 3) = ((e / 3 : ℕ) : ℤ) := (Int.natCast_ediv e 3).symm
      rw [hm]
      push_cast
      rfl
    have hs : ‖(Real.sqrt (Fintype.card k : ℝ) : ℂ)⁻¹‖ =
        (Real.sqrt (Fintype.card k : ℝ))⁻¹ := by
      simp [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hspos : 0 < Real.sqrt (Fintype.card k : ℝ) := Real.sqrt_pos.mpr hQ0
    have hsq := Real.sq_sqrt hQ0.le
    have hrnon : 0 ≤ (Fintype.card k : ℝ).rpow (-(e / 3 : ℕ) : ℝ) :=
      Real.rpow_nonneg hQ0.le _
    simp only [sexticSphericalCoefficient, if_neg (by omega : ¬(e : ℤ) < 0)]
    by_cases hm0 : e % 3 = 0
    · rw [if_pos (by omega), hp, betaLocal, if_neg he, if_neg (by omega), if_pos hm0]
      have hr : (Fintype.card k : ℝ).rpow ((1/2 : ℝ) - (e / 3 : ℕ)) =
          (Fintype.card k : ℝ).rpow (-(e / 3 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        change _ = (Fintype.card k : ℝ).rpow (-(e / 3 : ℕ) : ℝ) *
          (Fintype.card k : ℝ).rpow (1 / 2 : ℝ)
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_add hQ0]
        congr 1; ring
      rw [hr, div_le_iff₀ hspos]
      nlinarith
    · rw [if_neg (by omega)]
      by_cases hm1 : e % 3 = 1
      · rw [if_pos (by omega), norm_mul, norm_mul, norm_mul, hp, hs, hg,
          inv_mul_cancel₀ hspos.ne', mul_one, betaLocal, if_neg he, if_pos hm1]
        rw [div_le_iff₀ hspos]
        have hinv : (Real.sqrt (Fintype.card k : ℝ))⁻¹ * ((Fintype.card k : ℝ) - 1) ≤
            Real.sqrt (Fintype.card k : ℝ) := by
          rw [← div_eq_inv_mul, div_le_iff₀ hspos]
          nlinarith
        nlinarith
      · rw [if_neg (by omega)]
        simp [betaLocal, he, hm0, hm1]
  · rw [sexticReflectedNonzeroDigits_eq_zero χ ψ hχ hψ hQ _ _ _ one_ne_zero
      (Or.inr (Or.inr ⟨he0, hj⟩)), norm_zero]
    exact betaLocal_nonneg _ hQ2 e

private theorem scalar_norm_le (A : SArithmeticData F) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p, (ψ p).IsPrimitive) (p : ExteriorPrime A) (j : Fin 6) (e : ℕ) :
    ‖scalar A σ ψ p j e‖ ≤ betaLocal (idealNorm p.val.asIdeal) e := by
  have hn : idealNorm p.val.asIdeal = (Fintype.card (DHCubic.Residue F p.val) : ℝ) := by
    simp [idealNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [hn]
  exact digit_scalar_norm_le _ _ (residue_order A σ p) (hψ p) (residue_coprime A p) j e

private theorem omegaScalar_norm_le (A : SArithmeticData F) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p, (ψ p).IsPrimitive) (p : ExteriorPrime A) :
    ‖omegaScalar A σ ψ p‖ ≤ 1 := by
  simpa [omegaScalar, betaLocal_zero] using scalar_norm_le A σ ψ hψ p 1 0

private theorem prod_norm_le_one {ι : Type*} [Fintype ι] (f : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) : ‖∏ i, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i)

private theorem mul_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg a, norm_nonneg b]

private theorem pow_norm_le_one {a : ℂ} (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg a) ha

private theorem rho_bound (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p, (ψ p).IsPrimitive) (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (T : Frozen A) (d : A.Exterior) : ‖rho A G U σ ψ L T d‖ ≤ 1 := by
  unfold rho
  apply mul_norm_le_one
  · apply mul_norm_le_one
    · simp [norm_pow, hL]
    · apply prod_norm_le_one
      intro p
      apply mul_norm_le_one
      · exact omegaScalar_norm_le A σ ψ hψ _
      · exact symbol_norm_le A σ _ _
  · apply prod_norm_le_one
    intro p
    exact symbol_zpow_norm_le A σ _ _ _

private theorem lambda_bound (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p, (ψ p).IsPrimitive) (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (T : Frozen A) (c : A.Exterior) : ‖lambda A G U σ ψ L T c‖ ≤ 1 := by
  unfold lambda
  apply mul_norm_le_one
  · apply mul_norm_le_one
    · simp [norm_inv, hL]
    · apply prod_norm_le_one
      intro p
      exact pow_norm_le_one (symbol_norm_le A σ _ _) _
  · apply prod_norm_le_one
    intro p
    apply mul_norm_le_one
    · exact (norm_gaussTwo A σ ψ hψ _).le
    · exact pow_norm_le_one (symbol_norm_le A σ _ _) _

private theorem omega_bound (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p, (ψ p).IsPrimitive) (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (T : Frozen A) : ‖omega A G U σ ψ L T‖ ≤ omegaMajorant A T := by
  have hinactive : ‖∏ p ∈ support T.h.val \ support T.f.val,
      (1 - (idealNorm p.asIdeal : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro p hp
    have hQ := idealNorm_prime_ge_two p.asIdeal p.prime
    have hqi : (idealNorm p.asIdeal)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
    have hnon : 0 ≤ (idealNorm p.asIdeal)⁻¹ := inv_nonneg.mpr (by linarith)
    rw [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  unfold omega
  rw [norm_mul, norm_mul, norm_inv, hL, inv_one, mul_one]
  have hprod : ‖∏ p : {p // p ∈ support T.f.val},
      scalar A σ ψ (supportPrime A T.f p) (powerfulIndex A T p.val)
        (idealPrimeExponent p.val.asIdeal T.a.val) *
      symbol A σ (supportPrime A T.f p) (frozenArgument A G U T (supportPrime A T.f p)) ^
        phaseExponent (powerfulIndex A T p.val) (idealPrimeExponent p.val.asIdeal T.a.val)‖ ≤
      omegaMajorant A T := by
    rw [norm_prod]
    unfold omegaMajorant
    rw [Finset.prod_subtype (support T.f.val) (fun _ => Iff.rfl)]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro p _
    rw [norm_mul]
    have hs := scalar_norm_le A σ ψ hψ (supportPrime A T.f p)
      (powerfulIndex A T p.val) (idealPrimeExponent p.val.asIdeal T.a.val)
    have hsy := pow_norm_le_one (symbol_norm_le A σ (supportPrime A T.f p)
      (frozenArgument A G U T (supportPrime A T.f p)))
      (phaseExponent (powerfulIndex A T p.val) (idealPrimeExponent p.val.asIdeal T.a.val))
    rw [norm_pow] at hsy ⊢
    change ‖scalar A σ ψ (supportPrime A T.f p) _ _‖ ≤
      betaLocal (idealNorm p.val.asIdeal) _ at hs
    nlinarith [norm_nonneg (scalar A σ ψ (supportPrime A T.f p)
      (powerfulIndex A T p.val) (idealPrimeExponent p.val.asIdeal T.a.val)),
      pow_nonneg (norm_nonneg (symbol A σ (supportPrime A T.f p)
        (frozenArgument A G U T (supportPrime A T.f p))))
        (phaseExponent (powerfulIndex A T p.val) (idealPrimeExponent p.val.asIdeal T.a.val))]
  nlinarith [norm_nonneg (∏ p : {p // p ∈ support T.f.val},
      scalar A σ ψ (supportPrime A T.f p) (powerfulIndex A T p.val)
        (idealPrimeExponent p.val.asIdeal T.a.val) *
      symbol A σ (supportPrime A T.f p) (frozenArgument A G U T (supportPrime A T.f p)) ^
        phaseExponent (powerfulIndex A T p.val) (idealPrimeExponent p.val.asIdeal T.a.val))]

theorem factors_norm_le (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x : Fˣ, ‖L x‖ = 1)
    (T : Frozen A) (d c : A.Exterior) :
    ‖omega A G U σ ψ L T‖ ≤ omegaMajorant A T ∧
    ‖rho A G U σ ψ L T d‖ ≤ 1 ∧ ‖lambda A G U σ ψ L T c‖ ≤ 1 := by
  exact ⟨omega_bound A G U σ ψ hψ L hL T, rho_bound A G U σ ψ hψ L hL T d,
    lambda_bound A G U σ ψ hψ L hL T c⟩

private theorem unitResidue_mul (p : HeightOneSpectrum (𝓞 F)) (x y : Fˣ)
    (hx : order p x = 0) (hy : order p y = 0) :
    unitResidue p (x*y) = unitResidue p x * unitResidue p y := by
  have hxy : order p (x*y) = 0 := by rw [order_mul]; omega
  have htx : IsUnitResidue p x (unitResidue p x) := by
    simpa [unitResidue, hx] using (existsUnique_unitResidue p x hx).exists.choose_spec
  have hty : IsUnitResidue p y (unitResidue p y) := by
    simpa [unitResidue, hy] using (existsUnique_unitResidue p y hy).exists.choose_spec
  obtain ⟨a, b, ha, hb, hxeq, hta⟩ := htx
  obtain ⟨c, d, hc, hd, hyeq, htc⟩ := hty
  have hxyres : IsUnitResidue p (x * y)
      (unitResidue p x * unitResidue p y) := by
    refine ⟨a*c, b*d, ?_, ?_, ?_, ?_⟩
    · exact fun h => (p.isPrime.mem_or_mem h).elim ha hc
    · exact fun h => (p.isPrime.mem_or_mem h).elim hb hd
    · simp only [Units.val_mul, hxeq, hyeq, map_mul]
      ring
    · rw [hta, htc, map_mul, map_mul]
      ring
  exact ((existsUnique_unitResidue p (x * y) hxy).unique
    (by simpa [unitResidue, hxy] using
      (existsUnique_unitResidue p (x*y) hxy).exists.choose_spec) hxyres)

private theorem symbol_mul (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x y : Fˣ) (hx : order p.val x = 0)
    (hy : order p.val y = 0) :
    symbol A σ p (x*y) = symbol A σ p x * symbol A σ p y := by
  simp only [symbol, unitResidue_mul p.val x y hx hy, map_mul]

private theorem order_one (p : HeightOneSpectrum (𝓞 F)) : order p (1 : Fˣ) = 0 := by
  simp [ThetaBranch.order]
private theorem order_inv_exact (p : HeightOneSpectrum (𝓞 F)) (x : Fˣ) :
    order p x⁻¹ = -order p x := by
  have h := order_mul p x x⁻¹
  rw [mul_inv_cancel, order_one] at h
  omega
private theorem symbol_inv (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x : Fˣ) (hx : order p.val x = 0) :
    symbol A σ p x⁻¹ = (symbol A σ p x)⁻¹ := by
  have hn : symbol A σ p x ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr (unitResidue_ne_zero p.val x hx))
  have h := symbol_mul A σ p x x⁻¹ hx (by rw [order_inv_exact, hx, neg_zero])
  rw [mul_inv_cancel, symbol_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm
private theorem symbol_pow (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x : Fˣ) (n : ℕ) (hx : order p.val x = 0) :
    symbol A σ p (x^n) = symbol A σ p x ^ n := by
  induction n with
  | zero => simp [symbol_one]
  | succ n ih => rw [pow_succ, symbol_mul _ _ _ _ _ (by rw [order_pow,hx,mul_zero]) hx, ih, pow_succ]
private theorem symbol_zpow (A : SArithmeticData F) (σ : F →+* ℂ)
    (p : ExteriorPrime A) (x : Fˣ) (z : ℤ) (hx : order p.val x = 0) :
    symbol A σ p (x^z) = symbol A σ p x ^ z := by
  cases z with
  | ofNat n => exact symbol_pow A σ p x n hx
  | negSucc n =>
    rw [zpow_negSucc, symbol_inv _ _ _ _ (by rw [order_pow,hx,mul_zero]), symbol_pow _ _ _ _ _ hx,
      zpow_negSucc]
private theorem coordinate_coprime_d (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) :
    D.d.val ⊔ v.c.val = ⊤ := by
  have hle : v.c.val*v.n.val ⊔ D.d.val*b.f.val ≤ v.c.val ⊔ D.d.val :=
    sup_le_sup Ideal.mul_le_left Ideal.mul_le_left
  rw [sup_comm]; exact top_le_iff.mp (v.coprime.ge.trans hle)
private theorem coordinate_coprime_f (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) :
    v.c.val ⊔ b.f.val = ⊤ := by
  have hle : v.c.val*v.n.val ⊔ D.d.val*b.f.val ≤ v.c.val ⊔ b.f.val :=
    sup_le_sup Ideal.mul_le_left Ideal.mul_le_right
  exact top_le_iff.mp (v.coprime.ge.trans hle)
private theorem symbol_generator_unit (A : SArithmeticData F) (G : AllowedRecipe A)
    (I J : A.Exterior) (p : ExteriorPrime A) (hp : p.val ∈ support I.val)
    (hc : I.val ⊔ J.val = ⊤) : order p.val (G.generator J) = 0 := by
  rw [generator_order]
  exact_mod_cast exp_zero p.val I.val J.val hp hc
private theorem d_argument_split (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : {p // p ∈ support D.d.val}) :
    symbol A σ (supportPrime A D.d p) (dArgument A G U m D b v (supportPrime A D.d p)) =
    symbol A σ (supportPrime A D.d p)
      ((U.representative v.epsilon).val * G.generator v.a * G.generator v.n ^ 3 *
        (G.generator D.d / G.generator (primeIdeal A (supportPrime A D.d p))) ^ (-2 : ℤ) *
        G.generator b.f ^ (-2 : ℤ)) *
      symbol A σ (supportPrime A D.d p) (G.generator v.c) := by
  have hc := symbol_generator_unit A G D.d v.c (supportPrime A D.d p) p.property
    (coordinate_coprime_d A G m D b v)
  have he : dArgument A G U m D b v (supportPrime A D.d p) =
      ((U.representative v.epsilon).val * G.generator v.a * G.generator v.n ^ 3 *
        (G.generator D.d / G.generator (primeIdeal A (supportPrime A D.d p))) ^ (-2 : ℤ) *
        G.generator b.f ^ (-2 : ℤ)) * G.generator v.c := by
    unfold dArgument
    ac_rfl
  have hunit := (coefficient_arguments_units A G U m D b v).1 (supportPrime A D.d p) p.property
  rw [he, order_mul, hc, add_zero] at hunit
  rw [he, symbol_mul A σ _ _ _ hunit hc]
private theorem c_argument_split (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : {p // p ∈ support v.c.val}) :
    symbol A σ (supportPrime A v.c p) (cArgument A G U m D b v (supportPrime A v.c p)) ^ 2 =
    symbol A σ (supportPrime A v.c p)
      ((U.representative v.epsilon).val * G.generator v.a *
        (G.generator v.c / G.generator (primeIdeal A (supportPrime A v.c p))) *
        G.generator b.f ^ (-2 : ℤ)) ^ 2 *
      symbol A σ (supportPrime A v.c p) (G.generator D.d) ^ (-4 : ℤ) := by
  have hdc := coordinate_coprime_d A G m D b v
  have hd := symbol_generator_unit A G v.c D.d (supportPrime A v.c p) p.property
    (by rw [sup_comm]; exact hdc)
  have he : cArgument A G U m D b v (supportPrime A v.c p) =
      ((U.representative v.epsilon).val * G.generator v.a *
        (G.generator v.c / G.generator (primeIdeal A (supportPrime A v.c p))) *
        G.generator b.f ^ (-2 : ℤ)) * G.generator D.d ^ (-2 : ℤ) := by
    simp only [cArgument, mul_zpow]
    ac_rfl
  have hd2 : order (supportPrime A v.c p).val (G.generator D.d ^ (-2 : ℤ)) = 0 := by
    simp only [zpow_neg, zpow_ofNat, order_inv, order_pow, hd, mul_zero, neg_zero]
  have hunit := (coefficient_arguments_units A G U m D b v).2.2 (supportPrime A v.c p) p.property
  rw [he, order_mul, hd2, add_zero] at hunit
  rw [he, symbol_mul A σ _ _ _ hunit hd2, symbol_zpow A σ _ _ _ hd, mul_pow]
  congr 1
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

private theorem radical_dvd (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : idealRadical I ∣ I := by
  have hd := Multiset.toFinset_prod_dvd_prod (normalizedFactors I)
  have he : (normalizedFactors I).prod = I := (associated_iff_eq.mp (prod_normalizedFactors hI))
  rw [he] at hd
  simpa only [idealRadical, idealPrimeSupport, id_eq] using hd
private theorem f_argument_split (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : {p // p ∈ support b.f.val}) (j : Fin 6) :
    symbol A σ (supportPrime A b.f p) (fArgument A G U m D b v (supportPrime A b.f p)) ^
      phaseExponent j (idealPrimeExponent p.val.asIdeal v.a.val) =
    symbol A σ (supportPrime A b.f p)
      (frozenArgument A G U (freeze A G m D b v) (supportPrime A b.f p)) ^
      phaseExponent j (idealPrimeExponent p.val.asIdeal v.a.val) *
    symbol A σ (supportPrime A b.f p) (G.generator D.d) ^
      (-2 * (phaseExponent j (idealPrimeExponent p.val.asIdeal v.a.val) : ℤ)) *
    symbol A σ (supportPrime A b.f p) (G.generator v.c) ^
      phaseExponent j (idealPrimeExponent p.val.asIdeal v.a.val) := by
  have hc := symbol_generator_unit A G b.f v.c (supportPrime A b.f p) p.property
    (by rw [sup_comm]; exact coordinate_coprime_f A G m D b v)
  have hfd : b.f.val ⊔ D.d.val = ⊤ := by
    have hfh : D.h.val ≤ b.f.val := by
      have hrad : idealRadical D.h.val ∣ D.h.val := radical_dvd D.h.val D.h.property.1
      exact Ideal.dvd_iff_le.mp (dvd_trans b.divides_radical hrad)
    exact top_le_iff.mp (D.coprime.ge.trans (sup_le_sup hfh le_rfl))
  have hd := symbol_generator_unit A G b.f D.d (supportPrime A b.f p) p.property hfd
  have hd2 : order (supportPrime A b.f p).val (G.generator D.d ^ (-2 : ℤ)) = 0 := by
    simp only [zpow_neg, zpow_ofNat, order_inv, order_pow, hd, mul_zero, neg_zero]
  have he : fArgument A G U m D b v (supportPrime A b.f p) =
      (frozenArgument A G U (freeze A G m D b v) (supportPrime A b.f p) *
        G.generator D.d ^ (-2 : ℤ)) * G.generator v.c := by
    simp only [fArgument, frozenArgument, freeze]
    ac_rfl
  have hunit := (coefficient_arguments_units A G U m D b v).2.1 (supportPrime A b.f p) p.property
  rw [he, order_mul, order_mul, hd2, hc, add_zero, add_zero] at hunit
  rw [he, symbol_mul A σ _ _ _ (by rw [order_mul,hunit,hd2,zero_add]) hc,
    symbol_mul A σ _ _ _ hunit hd2, symbol_zpow A σ _ _ _ hd, mul_pow, mul_pow]
  congr 2
  rw [← zpow_natCast, ← zpow_mul]
private theorem active_row_index (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b)
    (p : {p // p ∈ support b.f.val}) :
    rowIndex A m p.val = powerfulIndex A (freeze A G m D b v) p.val := by
  have hf : D.h.val ≤ b.f.val := Ideal.dvd_iff_le.mp
    (dvd_trans b.divides_radical (radical_dvd D.h.val D.h.property.1))
  have hfac : p.val.asIdeal ∈ normalizedFactors b.f.val := by
    simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using p.property
  have hp : p.val ∈ support D.h.val := by
    have hdiv : p.val.asIdeal ∣ D.h.val := Ideal.dvd_iff_le.mpr
      (hf.trans (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hfac)))
    simpa only [support, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using
      (mem_normalizedFactors_iff D.h.property.1).mpr ⟨p.val.prime, hdiv⟩
  have hv : order p.val (ThetaReflectionData.rowUnit A m) =
      (idealPrimeExponent p.val.asIdeal D.h.val : ℤ) := by
    rw [D.row_eq, order_mul, order_U A D.epsilon p.val (support_outside A D.h p.val hp), zero_add,
      generator_order A G D.rowIdeal ⟨p.val,support_outside A D.h p.val hp⟩, D.factorization]
    simp only [idealPrimeExponent, normalizedFactors_mul D.h.property.1 D.d.property.1, Multiset.count_add]
    rw [show (normalizedFactors D.d.val).count p.val.asIdeal = 0 from
      exp_zero p.val D.h.val D.d.val hp D.coprime]
    simp
  apply Fin.ext
  simp only [rowIndex, powerfulIndex, freeze, hv]
  omega
private theorem masks_one (A : SArithmeticData F) (G : AllowedRecipe A)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) :
    rowMask A (freeze A G m D b v) D.d = 1 ∧
      columnMask A (freeze A G m D b v) v.c = 1 := by
  have hn : D.d.val ⊔ v.n.val = ⊤ := by
    have hle : v.c.val*v.n.val ⊔ D.d.val*b.f.val ≤ v.n.val ⊔ D.d.val :=
      sup_le_sup Ideal.mul_le_right Ideal.mul_le_left
    rw [sup_comm]
    exact top_le_iff.mp (v.coprime.ge.trans hle)
  constructor
  · unfold rowMask freeze
    rw [if_pos]
    exact ((Ideal.isCoprime_iff_sup_eq.mpr (by rw [sup_comm]; exact D.coprime)).mul_right
      (Ideal.isCoprime_iff_sup_eq.mpr hn)).sup_eq
  · change (if v.c.val ⊔ b.f.val = ⊤ then (1:ℂ) else 0) = 1
    rw [if_pos (coordinate_coprime_f A G m D b v)]
set_option maxHeartbeats 3000000 in
private theorem coefficient_split_squarefree (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (hrec : SquarefreeGeneratorReciprocity A G σ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) :
    exactCoefficient A G U σ ψ m D b v *
      (L (coordinateRepresentative A G U m D b v))⁻¹ =
    separatedCoefficient A G U σ ψ L (freeze A G m D b v) D.d v.c := by
  have hdc := coordinate_coprime_d A G m D b v
  have hm := masks_one A G m D b v
  have hmix := (mixed_phase_exact_squarefree A G σ hrec D.d v.c D.squarefree v.c_squarefree hdc).2
  have hLsplit : (L (coordinateRepresentative A G U m D b v))⁻¹ =
      (L ((U.representative v.epsilon).val * G.generator v.a * G.generator v.n ^ 3 *
        G.generator b.f ^ (-2:ℤ)))⁻¹ * L (G.generator D.d)^2 * (L (G.generator v.c))⁻¹ := by
    simp only [coordinateRepresentative, map_div, map_mul, map_pow, map_zpow, zpow_neg,
      zpow_ofNat, mul_inv, inv_div, inv_pow, inv_inv]
    simp only [map_inv, map_pow, inv_inv]
    ring
  unfold exactCoefficient separatedCoefficient
  rw [hm.1, hm.2]
  simp only [one_mul]
  simp_rw [d_argument_split A G U σ m D b v,
    f_argument_split A G U σ m D b v, c_argument_split A G U σ m D b v,
    active_row_index A G m D b v]
  simp only [omega, rho, lambda, freeze, powerfulIndex]
  rw [hLsplit, ← hmix]
  unfold mixedPhase idealSymbol
  simp only [Finset.prod_mul_distrib, ← Finset.prod_zpow]
  simp only [div_eq_mul_inv, mul_inv, frozenArgument, powerfulIndex, freeze]
  let H := ∏ p ∈ support D.h.val \ support b.f.val, (1 - (idealNorm p.asIdeal : ℂ)⁻¹)
  let O := ∏ p : {p // p ∈ support D.d.val}, omegaScalar A σ ψ (supportPrime A D.d p)
  let R := ∏ p : {p // p ∈ support D.d.val}, symbol A σ (supportPrime A D.d p)
    ((U.representative v.epsilon).val * G.generator v.a * G.generator v.n ^ 3 *
      (G.generator D.d / G.generator (primeIdeal A (supportPrime A D.d p))) ^ (-2:ℤ) *
      G.generator b.f ^ (-2:ℤ))
  let M := ∏ p : {p // p ∈ support D.d.val}, symbol A σ (supportPrime A D.d p) (G.generator v.c)
  let S := ∏ p : {p // p ∈ support b.f.val}, scalar A σ ψ (supportPrime A b.f p)
    (powerfulIndex A (freeze A G m D b v) p.val) (idealPrimeExponent p.val.asIdeal v.a.val)
  let W := ∏ p : {p // p ∈ support b.f.val}, symbol A σ (supportPrime A b.f p)
    (frozenArgument A G U (freeze A G m D b v) (supportPrime A b.f p)) ^
    phaseExponent (powerfulIndex A (freeze A G m D b v) p.val) (idealPrimeExponent p.val.asIdeal v.a.val)
  let P := ∏ p : {p // p ∈ support b.f.val}, symbol A σ (supportPrime A b.f p) (G.generator D.d) ^
    (-2 * (phaseExponent (powerfulIndex A (freeze A G m D b v) p.val)
      (idealPrimeExponent p.val.asIdeal v.a.val) : ℤ))
  let Q := ∏ p : {p // p ∈ support b.f.val}, symbol A σ (supportPrime A b.f p) (G.generator v.c) ^
    phaseExponent (powerfulIndex A (freeze A G m D b v) p.val) (idealPrimeExponent p.val.asIdeal v.a.val)
  let G2 := ∏ p : {p // p ∈ support v.c.val}, gaussTwo A σ ψ (supportPrime A v.c p)
  let C2 := ∏ p : {p // p ∈ support v.c.val}, symbol A σ (supportPrime A v.c p)
    ((U.representative v.epsilon).val * G.generator v.a *
      (G.generator v.c / G.generator (primeIdeal A (supportPrime A v.c p))) *
      G.generator b.f ^ (-2:ℤ)) ^ 2
  let N := ∏ p : {p // p ∈ support v.c.val}, symbol A σ (supportPrime A v.c p) (G.generator D.d) ^ (-4:ℤ)
  let Ll := (L ((U.representative v.epsilon).val * G.generator v.a * G.generator v.n ^ 3 *
      G.generator b.f ^ (-2:ℤ)))⁻¹
  let Ld := L (G.generator D.d)^2
  let Lc := (L (G.generator v.c))⁻¹
  let den := (Real.sqrt (A.exteriorNorm v.c) : ℂ)⁻¹ * (A.exteriorNorm v.n : ℂ)⁻¹
  change H * den * (O * (R * M)) * (S * ((W * P) * Q)) * (G2 * (C2 * N)) *
    (Ll * Ld * Lc) = H * Ll * (S * W) * (Ld * (O * R) * P) *
      ((Lc * Q) * (G2 * C2)) * (M * N) * den
  ring

theorem exact_coefficient_separated_squarefree (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x : Fˣ, ‖L x‖ = 1)
    (hrec : SquarefreeGeneratorReciprocity A G σ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) :
    exactCoefficient A G U σ ψ m D b v *
      (L (coordinateRepresentative A G U m D b v))⁻¹ =
    separatedCoefficient A G U σ ψ L (freeze A G m D b v) D.d v.c := by
  exact coefficient_split_squarefree A G U σ ψ L hrec m D b v

def profileIndex (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (T : Frozen A) (sd sc : G.B) : A.V :=
  ThetaReflectionData.rationalClass A (U.representative T.epsilon).val *
    ThetaReflectionData.rationalClass A (G.generator T.a) * (sc : A.V) *
    ThetaReflectionData.rationalClass A (G.generator T.n) ^ 3 *
    (sd : A.V) ^ (-2 : ℤ) *
    ThetaReflectionData.rationalClass A (G.generator T.f) ^ (-2 : ℤ)

def profileArgument (A : SArithmeticData F) (T : Frozen A)
    (d c : A.Exterior) (Z : ℝ) : ℝ :=
  Z * A.exteriorNorm T.a * A.exteriorNorm c * A.exteriorNorm T.n ^ 3 /
    (A.exteriorNorm d ^ 2 * A.exteriorNorm T.f ^ 2)

 def normHom (A : SArithmeticData F) : A.G →* ℝ where
  toFun := A.norm
  map_one' := by simp [SArithmeticData.norm]
  map_mul' := by
    intro x y
    simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Units.val_mul,
      norm_mul, mul_pow, Finset.prod_mul_distrib]
    ring
private theorem norm_div (A : SArithmeticData F) (x y : A.G) : A.norm (x / y) = A.norm x / A.norm y := by
  simp [SArithmeticData.norm, div_eq_mul_inv, norm_mul, norm_inv, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib, inv_pow]
  ring
private theorem gen_norm (A : SArithmeticData F) (G : AllowedRecipe A) (I : A.Exterior) :
  A.norm (A.diagonal (G.generator I)) = A.exteriorNorm I := by
  obtain ⟨r, hr, he⟩ := G.generates I
  exact A.generator_norm I r hr (G.generator I) he
private theorem U_norm (A : SArithmeticData F) (u : A.U) :
    A.norm (A.diagonal u.val) = 1 := by
  have h : A.diagonal (u.val ^ 6) ∈ A.Gamma := by
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem (powMonoidHom 6) u.property)
  have h6 : A.norm (A.diagonal u.val) ^ 6 = 1 := by
    have hh : A.norm (A.diagonal (u.val ^ 6)) = 1 := A.Gamma_le_G1 h
    change normHom A (A.diagonal (u.val ^ 6)) = 1 at hh
    have hh' := (show normHom A (A.diagonal u.val) ^ 6 = 1 by
      simpa only [map_pow] using hh)
    exact hh'
  apply (pow_eq_one_iff_of_nonneg _ (by decide : 6 ≠ 0)).mp h6
  dsimp [SArithmeticData.norm]
  positivity

theorem coordinate_class_norm (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (m : ThetaReflectionData.Row A)
    (D : RowFactorization A G m) (b : Branch A G m D)
    (v : Coordinates A G m D b) (sd sc : G.B)
    (hd : ThetaReflectionData.rationalClass A (G.generator D.d) = (sd : A.V))
    (hc : ThetaReflectionData.rationalClass A (G.generator v.c) = (sc : A.V)) (Z : ℝ) :
    ThetaReflectionData.frequencyClass A (coordinateFrequency A G U m D b v) =
      profileIndex A G U (freeze A G m D b v) sd sc ∧
    Z * ThetaReflectionData.frequencyNorm A (coordinateFrequency A G U m D b v) =
      profileArgument A (freeze A G m D b v) D.d v.c Z := by
  constructor
  · have he : coordinateRepresentative A G U m D b v =
        (U.representative v.epsilon).val * G.generator v.a * G.generator v.c *
          G.generator v.n ^ 3 * G.generator D.d ^ (-2 : ℤ) *
          G.generator b.f ^ (-2 : ℤ) := by
      dsimp [coordinateRepresentative]
      simp only [zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_pow, mul_inv]
      group
    simp only [coordinateFrequency, ThetaReflectionData.frequencyClass_mk, he,
      map_mul, map_pow, map_zpow, hd, hc, profileIndex, freeze]
  · simp only [coordinateFrequency, ThetaReflectionData.frequencyNorm_mk,
      coordinateRepresentative, map_div, map_mul, map_pow, norm_div]
    change Z * ((normHom A (A.diagonal (U.representative v.epsilon).val *
      A.diagonal (G.generator v.a) * A.diagonal (G.generator v.c) *
      A.diagonal (G.generator v.n) ^ 3)) /
      normHom A ((A.diagonal (G.generator D.d) * A.diagonal (G.generator b.f)) ^ 2)) = _
    simp only [map_pow, map_mul]
    change Z * (A.norm (A.diagonal (U.representative v.epsilon).val) *
      A.norm (A.diagonal (G.generator v.a)) * A.norm (A.diagonal (G.generator v.c)) *
      A.norm (A.diagonal (G.generator v.n)) ^ 3 /
      (A.norm (A.diagonal (G.generator D.d)) * A.norm (A.diagonal (G.generator b.f))) ^ 2) = _
    simp only [gen_norm, U_norm, one_mul, profileArgument, freeze, mul_pow]
    ring

end
end DedekindZetaZeroFree.ThetaPhaseSeparation

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.SeparatedProfileExpansion
section







namespace DedekindZetaZeroFree.RMSeparatedExpansion
noncomputable section
open scoped NumberField BigOperators Classical
open ThetaBranch ThetaPhaseSeparation

variable {F : Type} [Field F] [NumberField F]

def activeSupport (A : SArithmeticData F) (T : Frozen A) :
    ExteriorSquarefreeIdeal A.cS :=
  ⟨T.f, T.f_squarefree⟩

def rowClass (A : SArithmeticData F) (G : AllowedRecipe A)
    (d : A.Exterior) : G.B :=
  ⟨ThetaReflectionData.rationalClass A (G.generator d), G.allowed d⟩

def termClass (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (T : Frozen A) (d c : A.Exterior) : A.V :=
  profileIndex A G U T (rowClass A G d) (rowClass A G c)

def summand (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ) (T : Frozen A)
    (d : A.Exterior) (c : ExteriorSquarefreeIdeal A.cS) (Z : ℝ) : ℂ :=
  separatedCoefficient A G U σ ψ L T d c.val *
    H (termClass A G U T d c.val) (profileArgument A T d c.val Z)

abbrev Index (A : SArithmeticData F) (h : A.Exterior) :=
  {T : Frozen A // T.h = h} × ExteriorSquarefreeIdeal A.cS

def expansion (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ) (h d : A.Exterior) (Z : ℝ) : ℂ :=
  ∑' i : Index A h, summand A G U σ ψ L H i.1.val d i.2 Z

theorem omegaMajorant_eq_betaIdeal (A : SArithmeticData F) (T : Frozen A) :
    omegaMajorant A T = betaIdeal (activeSupport A T) T.a.val := by
  rw [betaIdeal, if_pos ⟨T.a.property.1, T.a.property.2, T.a_supported⟩]
  unfold omegaMajorant support activeSupport
  refine Finset.prod_preimage IsDedekindDomain.HeightOneSpectrum.asIdeal
    (idealPrimeSupport T.f.val) _
    (fun p => betaLocal (idealNorm p) (idealPrimeExponent p T.a.val)) ?_
  intro p hp hprange
  exfalso
  apply hprange
  have hprime : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p
    (by simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hp)
  exact ⟨IsDedekindDomain.HeightOneSpectrum.ofPrime hprime, rfl⟩

theorem factors_norm_le_betaIdeal (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x : Fˣ, ‖L x‖ = 1)
    (T : Frozen A) (d c : A.Exterior) :
    ‖omega A G U σ ψ L T‖ ≤ betaIdeal (activeSupport A T) T.a.val ∧
    ‖rho A G U σ ψ L T d‖ ≤ 1 ∧ ‖lambda A G U σ ψ L T c‖ ≤ 1 := by
  simpa only [omegaMajorant_eq_betaIdeal] using
    factors_norm_le A G U σ ψ hψ L hL T d c

theorem separatedCoefficient_support (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (T : Frozen A) (d c : A.Exterior) :
    separatedCoefficient A G U σ ψ L T d c =
      if d.val ⊔ (T.h.val * T.n.val) = ⊤ ∧ c.val ⊔ T.f.val = ⊤ ∧
          d.val ⊔ c.val = ⊤ then
        omega A G U σ ψ L T * rho A G U σ ψ L T d *
          lambda A G U σ ψ L T c * idealSymbol A σ d (G.generator c) ^ 3 /
            ((Real.sqrt (A.exteriorNorm c) : ℂ) * (A.exteriorNorm T.n : ℂ))
      else 0 := by
  simp only [separatedCoefficient, rowMask, columnMask, quadraticPairing]
  split_ifs <;> simp_all

theorem coordinate_summand_exact_squarefree (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x : Fˣ, ‖L x‖ = 1)
    (hrec : SquarefreeGeneratorReciprocity A G σ) (H : A.V → ℝ → ℂ)
    (m : ThetaReflectionData.Row A) (D : RowFactorization A G m)
    (b : Branch A G m D) (v : Coordinates A G m D b) (Z : ℝ) :
    exactCoefficient A G U σ ψ m D b v *
        (L (coordinateRepresentative A G U m D b v))⁻¹ *
        H (ThetaReflectionData.frequencyClass A (coordinateFrequency A G U m D b v))
          (Z * ThetaReflectionData.frequencyNorm A (coordinateFrequency A G U m D b v)) =
      summand A G U σ ψ L H (freeze A G m D b v) D.d ⟨v.c, v.c_squarefree⟩ Z := by
  rw [exact_coefficient_separated_squarefree A G U σ ψ hψ L hL hrec m D b v]
  obtain ⟨hc, hn⟩ := coordinate_class_norm A G U m D b v
    (rowClass A G D.d) (rowClass A G v.c) rfl rfl Z
  simp only [summand, termClass, hc, hn]

def FiniteProfiles (A : SArithmeticData F) (H : A.V → ℝ → ℂ) : Prop :=
  ∃ (I : Finset A.V) (P : I → ℝ → ℂ),
    (∀ v, ∃ i : I, H v = P i) ∧
    (∀ i, ContDiff ℝ 2 (logProfile (P i))) ∧
    ∀ (B : ℝ), 0 < B → ∃ K : ℝ, 0 < K ∧
      ∀ (i : I) (j : ℕ), j ≤ 2 → ∀ x : ℝ, 0 < x →
        ‖iteratedDeriv j (logProfile (P i)) (Real.log x)‖ ≤
          K * min (Real.rpow x (1 / 8)) (Real.rpow x (-B))

def FiniteProfileFamily (A : SArithmeticData F)
    (H : A.UnitQuotient → A.V → ℝ → ℂ) : Prop :=
  ∃ (I : Finset (A.UnitQuotient × A.V)) (P : I → ℝ → ℂ),
    (∀ u v, ∃ i : I, H u v = P i) ∧
    (∀ i, ContDiff ℝ 2 (logProfile (P i))) ∧
    ∀ (B : ℝ), 0 < B → ∃ K : ℝ, 0 < K ∧
      ∀ (i : I) (j : ℕ), j ≤ 2 → ∀ x : ℝ, 0 < x →
        ‖iteratedDeriv j (logProfile (P i)) (Real.log x)‖ ≤
          K * min (Real.rpow x (1 / 8)) (Real.rpow x (-B))

end
end DedekindZetaZeroFree.RMSeparatedExpansion

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.LocalizedFourierProfiles
section






namespace DedekindZetaZeroFree.RMFourierProfile
noncomputable section
open MeasureTheory
open scoped ContDiff

def IsCutoff (ξ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧
    Set.EqOn ξ (fun _ => 1) (Set.Icc (-2 * Real.log 2) (Real.log 2))

def UniformLogBounds {I : Type*} (P : I → ℝ → ℂ) : Prop :=
  (∀ i, ContDiff ℝ 2 (logProfile (P i))) ∧
    ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧
      ∀ (i : I) (k : ℕ), k ≤ 2 → ∀ y : ℝ, 0 < y →
        ‖iteratedDeriv k (logProfile (P i)) (Real.log y)‖ ≤
          K * min (Real.rpow y (1 / 8)) (Real.rpow y (-B))

def localizedProfile (ξ : ℝ → ℝ) (Φ : ℝ → ℂ) (v : ℝ) : ℝ → ℂ :=
  fun x => (ξ x : ℂ) * Φ (v * Real.exp x)

def normPhase (t r : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t * Real.log r : ℝ) * Complex.I)

theorem norm_normPhase (t r : ℝ) (hr : 0 < r) :
    ‖normPhase t r‖ = 1 := by
  simp [normPhase, Complex.norm_exp]

private theorem fourier_norm_le (g : ℝ → ℂ) (t : ℝ) :
    ‖FourierTransform.fourier g t‖ ≤ ∫ x : ℝ, ‖g x‖ := by
  rw [Real.fourier_eq]
  calc
    ‖∫ x : ℝ, Real.fourierChar (-inner ℝ x t) • g x‖ ≤
        ∫ x : ℝ, ‖Real.fourierChar (-inner ℝ x t) • g x‖ := norm_integral_le_integral_norm _
    _ = _ := by simp

private theorem fourier_c2_majorant (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g)
    (hgi : ∀ n : ℕ, n ≤ 2 → Integrable (iteratedDeriv n g)) (t : ℝ) :
    ‖FourierTransform.fourier g t‖ ≤
      ((∫ x : ℝ, ‖g x‖) + (∫ x : ℝ, ‖iteratedDeriv 2 g x‖)) * (1 + t ^ 2)⁻¹ := by
  have hft := Real.fourier_iteratedDeriv (N := 2) (n := 2) hg
    (fun n hn => hgi n (by exact_mod_cast hn)) (by norm_num)
  have hpoint := congrFun hft t
  have hdecay := fourier_norm_le (iteratedDeriv 2 g) t
  rw [hpoint, norm_smul, norm_pow] at hdecay
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hdecay
  norm_num at hdecay
  have hsmall := fourier_norm_le g t
  have hcoef : 1 ≤ (2 * Real.pi) ^ 2 := by
    nlinarith [Real.pi_gt_three]
  have hsq : (2 * Real.pi * |t|) ^ 2 = (2 * Real.pi) ^ 2 * t ^ 2 := by
    rw [mul_pow, sq_abs]
  rw [hsq] at hdecay
  have hlarge : t ^ 2 * ‖FourierTransform.fourier g t‖ ≤
      ∫ x : ℝ, ‖iteratedDeriv 2 g x‖ := by
    calc
      t ^ 2 * ‖FourierTransform.fourier g t‖ ≤
          (2 * Real.pi) ^ 2 * (t ^ 2 * ‖FourierTransform.fourier g t‖) :=
        le_mul_of_one_le_left (by positivity) hcoef
      _ ≤ _ := by simpa only [mul_assoc] using hdecay
  have hsum : (1 + t ^ 2) * ‖FourierTransform.fourier g t‖ ≤
      (∫ x : ℝ, ‖g x‖) + (∫ x : ℝ, ‖iteratedDeriv 2 g x‖) := by nlinarith
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).2
  nlinarith

theorem fourier_c2_l1_bound (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g)
    (hgi : ∀ n : ℕ, n ≤ 2 → Integrable (iteratedDeriv n g)) :
    Integrable (FourierTransform.fourier g) ∧
    (∫ t : ℝ, ‖FourierTransform.fourier g t‖) ≤
      ((∫ x : ℝ, ‖g x‖) + (∫ x : ℝ, ‖iteratedDeriv 2 g x‖)) *
        (∫ t : ℝ, (1 + t ^ 2)⁻¹) := by
  let M := (∫ x : ℝ, ‖g x‖) + (∫ x : ℝ, ‖iteratedDeriv 2 g x‖)
  have hint : Integrable (fun t : ℝ => M * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul M
  have hf : Integrable (FourierTransform.fourier g) :=
    hint.mono' (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_fst.inner continuous_snd)
      (by simpa using hgi 0 (by omega))).aestronglyMeasurable
      (Filter.Eventually.of_forall (fourier_c2_majorant g hg hgi))
  refine ⟨hf, ?_⟩
  calc
    (∫ t : ℝ, ‖FourierTransform.fourier g t‖) ≤ ∫ t : ℝ, M * (1 + t ^ 2)⁻¹ :=
      integral_mono hf.norm hint (fourier_c2_majorant g hg hgi)
    _ = _ := integral_const_mul _ _

private theorem compact_iterated {f : ℝ → ℂ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n hn => simpa only [iteratedDeriv_succ] using hn.deriv

private theorem second_product (a f : ℝ → ℂ) (ha : ContDiff ℝ 2 a)
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    iteratedDeriv 2 (a * f) x =
      iteratedDeriv 2 a x * f x + 2 * deriv a x * deriv f x + a x * iteratedDeriv 2 f x := by
  rw [iteratedDeriv_mul ha.contDiffAt hf.contDiffAt]
  simp [Finset.sum_range_succ, iteratedDeriv_one]
  <;> ring

private theorem scaled_envelope (v x B : ℝ) (hv : 0 < v) :
    min (Real.rpow (v * Real.exp x) (1 / 8)) (Real.rpow (v * Real.exp x) (-B)) ≤
      (Real.exp (x * (1 / 8)) + Real.exp (x * (-B))) *
        min (Real.rpow v (1 / 8)) (Real.rpow v (-B)) := by
  have hp (r : ℝ) : Real.rpow (v * Real.exp x) r =
      Real.rpow v r * Real.exp (x * r) := by
    simp only [Real.rpow_eq_pow]
    rw [Real.mul_rpow hv.le (Real.exp_pos x).le,
      Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
  rw [hp, hp, mul_min_of_nonneg _ _ (by positivity)]
  simp only [Real.rpow_eq_pow]
  apply min_le_min
  · nlinarith [Real.rpow_pos_of_pos hv (1 / 8), Real.exp_pos (x * (-B))]
  · nlinarith [Real.rpow_pos_of_pos hv (-B), Real.exp_pos (x * (1 / 8))]

set_option maxHeartbeats 1200000 in

theorem uniform_fourier_l1 {I : Type*} [Fintype I]
    (ξ : ℝ → ℝ) (hξ : IsCutoff ξ) (P : I → ℝ → ℂ)
    (hP : UniformLogBounds P) :
    ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧
      ∀ (i : I) (v : ℝ), 0 < v →
        Integrable (localizedProfile ξ (P i) v) ∧
        Integrable (FourierTransform.fourier (localizedProfile ξ (P i) v)) ∧
        (∫ t : ℝ, ‖FourierTransform.fourier (localizedProfile ξ (P i) v) t‖) ≤
          K * min (Real.rpow v (1 / 8)) (Real.rpow v (-B)) := by
  intro B hB
  obtain ⟨L, hL, henv⟩ := hP.2 B hB
  let a : ℝ → ℂ := fun x => (ξ x : ℂ)
  have ha : ContDiff ℝ 2 a :=
    Complex.ofRealCLM.contDiff.comp (hξ.1.of_le (by norm_num))
  have hac : HasCompactSupport a := hξ.2.1.comp_left (g := Complex.ofReal) (by simp)
  let E : ℝ → ℝ := fun x => Real.exp (x * (1 / 8)) + Real.exp (x * (-B))
  have hEc : Continuous E := by dsimp [E]; fun_prop
  have hE (x : ℝ) : 0 ≤ E x := by dsimp [E]; positivity
  let W0 : ℝ → ℝ := fun x => ‖a x‖ * E x
  let W2 : ℝ → ℝ := fun x =>
    (‖iteratedDeriv 2 a x‖ + 2 * ‖iteratedDeriv 1 a x‖ + ‖a x‖) * E x
  have hW0 : Integrable W0 :=
    (ha.continuous.norm.mul hEc).integrable_of_hasCompactSupport hac.norm.mul_right
  have hW2 : Integrable W2 := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((ha.continuous_iteratedDeriv 2 (by norm_num)).norm.add
        (continuous_const.mul (ha.continuous_iteratedDeriv 1 (by norm_num)).norm)).add
        ha.continuous.norm).mul hEc
    · exact (((compact_iterated hac 2).norm.add
        ((compact_iterated hac 1).norm.mul_left)).add hac.norm).mul_right
  have hW0pos : 0 ≤ ∫ x, W0 x := integral_nonneg (fun x => mul_nonneg (norm_nonneg _) (hE x))
  have hW2pos : 0 ≤ ∫ x, W2 x := integral_nonneg (by intro x; dsimp [W2]; positivity)
  let J : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg (by intro t; positivity)
  refine ⟨L * ((∫ x, W0 x) + (∫ x, W2 x)) * J + 1, by positivity, ?_⟩
  intro i v hv
  let f : ℝ → ℂ := fun x => logProfile (P i) (x + Real.log v)
  have hf : ContDiff ℝ 2 f := (hP.1 i).comp (contDiff_id.add contDiff_const)
  have heq : localizedProfile ξ (P i) v = a * f := by
    funext x
    simp [localizedProfile, a, f, logProfile, Real.exp_add, Real.exp_log hv, mul_comm]
  have hg : ContDiff ℝ 2 (a * f) := ha.mul hf
  have hgc : HasCompactSupport (a * f) := hac.mul_right
  have hgi : ∀ n : ℕ, n ≤ 2 → Integrable (iteratedDeriv n (a * f)) := by
    intro n hn
    exact (hg.continuous_iteratedDeriv n (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      (compact_iterated hgc n)
  let m : ℝ := min (Real.rpow v (1 / 8)) (Real.rpow v (-B))
  have hm : 0 ≤ m := by dsimp [m]; exact le_min (Real.rpow_pos_of_pos hv _).le (Real.rpow_pos_of_pos hv _).le
  have hfb (n : ℕ) (hn : n ≤ 2) (x : ℝ) :
      ‖iteratedDeriv n f x‖ ≤ L * E x * m := by
    rw [show f = (fun x => logProfile (P i) (x + Real.log v)) from rfl,
      iteratedDeriv_comp_add_const]
    have hb := henv i n hn (v * Real.exp x) (mul_pos hv (Real.exp_pos x))
    rw [Real.log_mul hv.ne' (Real.exp_pos x).ne', Real.log_exp, add_comm] at hb
    calc
      _ ≤ L * min (Real.rpow (v * Real.exp x) (1 / 8))
          (Real.rpow (v * Real.exp x) (-B)) := hb
      _ ≤ L * (E x * m) := mul_le_mul_of_nonneg_left (scaled_envelope v x B hv) hL.le
      _ = _ := by ring
  have hb0 (x : ℝ) : ‖(a * f) x‖ ≤ W0 x * (L * m) := by
    have h := hfb 0 (by omega) x
    simp only [iteratedDeriv_zero] at h
    calc
      _ = ‖a x‖ * ‖f x‖ := norm_mul _ _
      _ ≤ ‖a x‖ * (L * E x * m) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by dsimp [W0]; ring
  have hb2 (x : ℝ) : ‖iteratedDeriv 2 (a * f) x‖ ≤ W2 x * (L * m) := by
    rw [second_product a f ha hf x]
    have h0 := hfb 0 (by omega) x
    have h1 := hfb 1 (by omega) x
    have h2 := hfb 2 (by omega) x
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
    calc
      _ ≤ ‖iteratedDeriv 2 a x * f x‖ + ‖2 * deriv a x * deriv f x‖ +
          ‖a x * iteratedDeriv 2 f x‖ := norm_add₃_le
      _ = ‖iteratedDeriv 2 a x‖ * ‖f x‖ + 2 * ‖deriv a x‖ * ‖deriv f x‖ +
          ‖a x‖ * ‖iteratedDeriv 2 f x‖ := by simp [norm_mul]
      _ ≤ ‖iteratedDeriv 2 a x‖ * (L * E x * m) +
          2 * ‖deriv a x‖ * (L * E x * m) + ‖a x‖ * (L * E x * m) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left h1 (by positivity)))
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = _ := by dsimp [W2]; simp only [iteratedDeriv_one]; ring
  have hi0 : (∫ x, ‖(a * f) x‖) ≤ (∫ x, W0 x) * (L * m) := by
    calc
      _ ≤ ∫ x, W0 x * (L * m) := integral_mono (by simpa using (hgi 0 (by omega)).norm)
        (hW0.mul_const _) hb0
      _ = _ := integral_mul_const _ _
  have hi2 : (∫ x, ‖iteratedDeriv 2 (a * f) x‖) ≤ (∫ x, W2 x) * (L * m) := by
    calc
      _ ≤ ∫ x, W2 x * (L * m) := integral_mono (hgi 2 (by omega)).norm (hW2.mul_const _) hb2
      _ = _ := integral_mul_const _ _
  obtain ⟨hfour, hfourb⟩ := fourier_c2_l1_bound (a * f) hg hgi
  rw [heq]
  refine ⟨by simpa using hgi 0 (by omega), hfour, ?_⟩
  calc
    _ ≤ ((∫ x, ‖(a * f) x‖) + (∫ x, ‖iteratedDeriv 2 (a * f) x‖)) * J := hfourb
    _ ≤ ((∫ x, W0 x) * (L * m) + (∫ x, W2 x) * (L * m)) * J :=
      mul_le_mul_of_nonneg_right (add_le_add hi0 hi2) hJ
    _ ≤ (L * ((∫ x, W0 x) + (∫ x, W2 x)) * J + 1) * m := by nlinarith

theorem fourier_inversion {I : Type*} [Fintype I]
    (ξ : ℝ → ℝ) (hξ : IsCutoff ξ) (P : I → ℝ → ℂ)
    (hP : UniformLogBounds P) (i : I) (v : ℝ) (hv : 0 < v) (x : ℝ) :
    localizedProfile ξ (P i) v x =
      FourierTransformInv.fourierInv
        (FourierTransform.fourier (localizedProfile ξ (P i) v)) x := by
  obtain ⟨K, hK, hbound⟩ := uniform_fourier_l1 ξ hξ P hP 1 (by norm_num)
  obtain ⟨hf, hff, _⟩ := hbound i v hv
  have heq : localizedProfile ξ (P i) v =
      fun x => (ξ x : ℂ) * logProfile (P i) (Real.log v + x) := by
    funext x
    simp [localizedProfile, logProfile, Real.exp_add, Real.exp_log hv]
  have hcont : Continuous (localizedProfile ξ (P i) v) := by
    rw [heq]
    exact (Complex.continuous_ofReal.comp hξ.1.continuous).mul
      ((hP.1 i).continuous.comp (continuous_const.add continuous_id))
  exact (hf.fourierInv_fourier_eq hff hcont.continuousAt).symm

theorem dyadic_log_mem (C D qc qd : ℝ) (hC : 0 < C) (hD : 0 < D)
    (hc : C ≤ qc ∧ qc < 2 * C) (hd : D ≤ qd ∧ qd < 2 * D) :
    Real.log (qc / C) - 2 * Real.log (qd / D) ∈
      Set.Icc (-2 * Real.log 2) (Real.log 2) := by
  have hqc : 0 < qc := lt_of_lt_of_le hC hc.1
  have hqd : 0 < qd := lt_of_lt_of_le hD hd.1
  have hc1 : 1 ≤ qc / C := (le_div_iff₀ hC).2 (by simpa using hc.1)
  have hd1 : 1 ≤ qd / D := (le_div_iff₀ hD).2 (by simpa using hd.1)
  have hc2 : qc / C ≤ 2 := (div_le_iff₀ hC).2 hc.2.le
  have hd2 : qd / D ≤ 2 := (div_le_iff₀ hD).2 hd.2.le
  have hlc0 : 0 ≤ Real.log (qc / C) := Real.log_nonneg hc1
  have hld0 : 0 ≤ Real.log (qd / D) := Real.log_nonneg hd1
  have hlc2 : Real.log (qc / C) ≤ Real.log 2 :=
    Real.log_le_log (div_pos hqc hC) hc2
  have hld2 : Real.log (qd / D) ≤ Real.log 2 :=
    Real.log_le_log (div_pos hqd hD) hd2
  constructor <;> linarith

theorem dyadic_separation {I : Type*} [Fintype I]
    (ξ : ℝ → ℝ) (hξ : IsCutoff ξ) (P : I → ℝ → ℂ)
    (hP : UniformLogBounds P) (i : I) (v C D qc qd : ℝ)
    (hv : 0 < v) (hC : 0 < C) (hD : 0 < D)
    (hc : C ≤ qc ∧ qc < 2 * C) (hd : D ≤ qd ∧ qd < 2 * D) :
    Integrable (fun t : ℝ =>
      FourierTransform.fourier (localizedProfile ξ (P i) v) t *
        normPhase t (qc / C) * normPhase (-2 * t) (qd / D)) ∧
    P i (v * (qc / C) / (qd / D) ^ 2) =
      ∫ t : ℝ, FourierTransform.fourier (localizedProfile ξ (P i) v) t *
        normPhase t (qc / C) * normPhase (-2 * t) (qd / D) := by
  have hqc : 0 < qc := lt_of_lt_of_le hC hc.1
  have hqd : 0 < qd := lt_of_lt_of_le hD hd.1
  have hr : 0 < qc / C := div_pos hqc hC
  have hs : 0 < qd / D := div_pos hqd hD
  let x := Real.log (qc / C) - 2 * Real.log (qd / D)
  let f := FourierTransform.fourier (localizedProfile ξ (P i) v)
  have hphase (t : ℝ) :
      Complex.exp ((2 * Real.pi * (t * x) : ℝ) * Complex.I) =
        normPhase t (qc / C) * normPhase (-2 * t) (qd / D) := by
    rw [normPhase, normPhase, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [x]
    push_cast
    ring
  have hcontphase (r : ℝ) : Continuous (fun t => normPhase t r) := by
    unfold normPhase
    fun_prop
  obtain ⟨K, hK, hbound⟩ := uniform_fourier_l1 ξ hξ P hP 1 (by norm_num)
  have hf : Integrable f := (hbound i v hv).2.1
  have hfirst : Integrable (fun t => f t * normPhase t (qc / C)) :=
    hf.mul_bdd (hcontphase _).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => (norm_normPhase t _ hr).le))
  have hall : Integrable
      (fun t => f t * normPhase t (qc / C) * normPhase (-2 * t) (qd / D)) :=
    hfirst.mul_bdd ((hcontphase _).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => (norm_normPhase (-2 * t) _ hs).le))
  refine ⟨hall, ?_⟩
  have hcut : ξ x = 1 := hξ.2.2 (dyadic_log_mem C D qc qd hC hD hc hd)
  have hexp : Real.exp x = (qc / C) / (qd / D) ^ 2 := by
    simp only [x, Real.exp_sub, Real.exp_log hr]
    rw [mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hs]
    norm_num
  have hinv := fourier_inversion ξ hξ P hP i v hv x
  rw [localizedProfile, hcut, Complex.ofReal_one, one_mul, hexp] at hinv
  convert hinv using 1
  · congr 1
    ring
  · rw [Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [real_inner_comm, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [mul_comm x t, hphase]
    ring

end
end DedekindZetaZeroFree.RMFourierProfile

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.FiniteProfileLogBounds
section






namespace DedekindZetaZeroFree.PrincipalMellinSource

noncomputable section
open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

theorem finiteProfileFamily_of_uniform_log_bounds
    (A : SArithmeticData F) [Finite A.UnitQuotient] [Finite A.V]
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hsmooth : ∀ u v, ContDiff ℝ 2 (logProfile (H u v)))
    (hbound : ∀ B : ℝ, 0 < B → ∀ j : ℕ, j ≤ 2 → ∃ K : ℝ, 0 ≤ K ∧
      ∀ u v x, 0 < x →
        ‖iteratedDeriv j (logProfile (H u v)) (Real.log x)‖ ≤
          K * min (Real.rpow x (1 / 8)) (Real.rpow x (-B))) :
    RMSeparatedExpansion.FiniteProfileFamily A H := by
  letI : Fintype A.UnitQuotient := Fintype.ofFinite _
  letI : Fintype A.V := Fintype.ofFinite _
  refine ⟨Finset.univ, fun i => H i.val.1 i.val.2, ?_, ?_, ?_⟩
  · intro u v
    exact ⟨⟨(u, v), Finset.mem_univ _⟩, rfl⟩
  · intro i
    exact hsmooth i.val.1 i.val.2
  · intro B hB
    obtain ⟨K0, hK0, hb0⟩ := hbound B hB 0 (by norm_num)
    obtain ⟨K1, hK1, hb1⟩ := hbound B hB 1 (by norm_num)
    obtain ⟨K2, hK2, hb2⟩ := hbound B hB 2 (by norm_num)
    refine ⟨max (max K0 K1) K2 + 1, by
      have h0 : (0 : ℝ) ≤ max (max K0 K1) K2 :=
        le_trans hK0 (le_trans (le_max_left K0 K1) (le_max_left _ K2))
      linarith, ?_⟩
    intro i j hj x hx
    have hmin : 0 ≤ min (Real.rpow x (1 / 8)) (Real.rpow x (-B)) :=
      le_min (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)
    have hle : ∀ K : ℝ, K ≤ max (max K0 K1) K2 →
        ‖iteratedDeriv j (logProfile (H i.val.1 i.val.2)) (Real.log x)‖ ≤
          K * min (Real.rpow x (1 / 8)) (Real.rpow x (-B)) →
        ‖iteratedDeriv j (logProfile (H i.val.1 i.val.2)) (Real.log x)‖ ≤
          (max (max K0 K1) K2 + 1) *
            min (Real.rpow x (1 / 8)) (Real.rpow x (-B)) := by
      intro K hK h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hmin)
    interval_cases j
    · exact hle K0 (le_trans (le_max_left K0 K1) (le_max_left _ K2)) (hb0 _ _ x hx)
    · exact hle K1 (le_trans (le_max_right K0 K1) (le_max_left _ K2)) (hb1 _ _ x hx)
    · exact hle K2 (le_max_right _ K2) (hb2 _ _ x hx)

end
end DedekindZetaZeroFree.PrincipalMellinSource

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ProfiledDyadicMasks
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

namespace RMMaskedDyadic
open MeasureTheory

theorem finite_integral_l2 {I : Type*} [Fintype I]
    (g : ℝ → I → ℂ) (hg : ∀ i, Integrable (fun t => g t i)) :
    Real.sqrt (∑ i, ‖∫ t, g t i‖ ^ 2) ≤
      ∫ t, Real.sqrt (∑ i, ‖g t i‖ ^ 2) := by
  let G : ℝ → EuclideanSpace ℂ I := fun t => WithLp.toLp 2 (g t)
  have hG : Integrable G := integrable_piLp_iff.mpr hg
  have he : (∫ t, G t) = WithLp.toLp 2 (fun i => ∫ t, g t i) := by
    ext i
    exact eval_integral_piLp hg i
  have hb := norm_integral_le_integral_norm (μ := volume) G
  rw [he, EuclideanSpace.norm_eq] at hb
  simpa only [EuclideanSpace.norm_eq, G, PiLp.toLp_apply] using hb

theorem finite_integral_l2_bound {I : Type*} [Fintype I]
    (g : ℝ → I → ℂ) (hg : ∀ i, Integrable (fun t => g t i))
    (W : ℝ → ℂ) (hW : Integrable W) (B : ℝ)
    (hbound : ∀ t, Real.sqrt (∑ i, ‖g t i‖ ^ 2) ≤ ‖W t‖ * B) :
    Real.sqrt (∑ i, ‖∫ t, g t i‖ ^ 2) ≤ (∫ t, ‖W t‖) * B := by
  apply (finite_integral_l2 g hg).trans
  rw [← integral_mul_const]
  apply integral_mono
  · exact (integrable_piLp_iff.mpr hg : Integrable
      (fun t => (WithLp.toLp 2 (g t) : EuclideanSpace ℂ I))).norm.congr
      (Filter.Eventually.of_forall fun t => EuclideanSpace.norm_eq _)
  · exact hW.norm.mul_const B
  · exact hbound

set_option maxHeartbeats 1000000 in
theorem finite_separated_sieve {I U : Type*} [Fintype I] [Fintype U]
    (a : U → I → ℂ) (P : U → I → ℂ) (W : ℝ → ℂ)
    (cp : ℝ → U → ℂ) (rp : ℝ → I → ℂ) (B : ℝ)
    (hW : Integrable W)
    (hpair : ∀ c d, Integrable (fun t => W t * cp t c * rp t d))
    (hP : ∀ c d, P c d = ∫ t, W t * cp t c * rp t d)
    (hrp : ∀ t d, ‖rp t d‖ = 1)
    (hbound : ∀ t, Real.sqrt (∑ d, ‖∑ c, a c d * cp t c‖ ^ 2) ≤ B) :
    Real.sqrt (∑ d, ‖∑ c, a c d * P c d‖ ^ 2) ≤ (∫ t, ‖W t‖) * B := by
  let g : ℝ → I → ℂ := fun t d => ∑ c, a c d * (W t * cp t c * rp t d)
  have hg : ∀ d, Integrable (fun t => g t d) := by
    intro d
    exact integrable_finsetSum _ (fun c _ => (hpair c d).const_mul (a c d))
  have he : ∀ d, (∑ c, a c d * P c d) = ∫ t, g t d := by
    intro d
    rw [integral_finsetSum _ (fun c _ => (hpair c d).const_mul (a c d))]
    apply Finset.sum_congr rfl
    intro c hc
    rw [integral_const_mul, ← hP c d]
  simp_rw [he]
  apply finite_integral_l2_bound g hg W hW B
  intro t
  have hvec : WithLp.toLp 2 (g t) = W t •
      (WithLp.toLp 2 (fun d => rp t d * ∑ c, a c d * cp t c) : EuclideanSpace ℂ I) := by
    ext d
    simp only [g, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  calc
    Real.sqrt (∑ d, ‖g t d‖ ^ 2) = ‖(WithLp.toLp 2 (g t) : EuclideanSpace ℂ I)‖ :=
      by simpa only [PiLp.toLp_apply] using
        (EuclideanSpace.norm_eq (WithLp.toLp 2 (g t) : EuclideanSpace ℂ I)).symm
    _ = ‖W t‖ * Real.sqrt (∑ d, ‖∑ c, a c d * cp t c‖ ^ 2) := by
      rw [hvec, norm_smul, EuclideanSpace.norm_eq]
      simp only [PiLp.toLp_apply, norm_mul, hrp, one_mul]
    _ ≤ ‖W t‖ * B := mul_le_mul_of_nonneg_left (hbound t) (norm_nonneg _)

 theorem finite_dyadic_harmonic_bound (F : Type) [Field F] [NumberField F] :
    ∃ H : ℝ, 0 < H ∧ ∀ (C : ℝ) (u : Finset (Ideal (𝓞 F))), 1 ≤ C →
      (∀ c ∈ u, C ≤ (Ideal.absNorm c : ℝ) ∧ (Ideal.absNorm c : ℝ) < 2 * C) →
      ∑ c ∈ u, (Ideal.absNorm c : ℝ)⁻¹ ≤ H := by
  obtain ⟨K, K', hK, hK', hcount⟩ := ideal_counting_harmonic_bounds F
  refine ⟨2 * K, by positivity, ?_⟩
  intro C u hC hu
  have hc0 : 0 < C := by linarith
  have hne (c) (hc : c ∈ u) : c ≠ ⊥ := by
    intro he
    have h := (hu c hc).1
    simp [he] at h
    linarith
  let f : ↥u → ↥(normBoundedIdeals F (2 * C)) := fun c =>
    ⟨⟨c.val, hne c.val c.property⟩, (hu c.val c.property).2.le⟩
  have hf : Function.Injective f := by
    intro c d he
    apply Subtype.ext
    exact congrArg (fun x : ↥(normBoundedIdeals F (2 * C)) => x.val.val) he
  haveI := (normBoundedIdeals_finite F (2 * C)).fintype
  have hcard : (u.card : ℝ) ≤ K * (2 * C) := by
    have hn := Fintype.card_le_of_injective f hf
    have hn' : u.card ≤ (normBoundedIdeals F (2 * C)).ncard := by
      rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hn
      exact hn
    have hk := (hcount Set.univ).1 (2 * C) (by linarith)
    simp only [Set.univ_inter] at hk
    exact (Nat.cast_le.mpr hn').trans hk
  calc
    ∑ c ∈ u, (Ideal.absNorm c : ℝ)⁻¹ ≤ ∑ c ∈ u, C⁻¹ := by
      apply Finset.sum_le_sum
      intro c hc
      exact (inv_le_inv₀ (hc0.trans_le (hu c hc).1) hc0).mpr (hu c hc).1
    _ = (u.card : ℝ) * C⁻¹ := by simp
    _ ≤ K * (2 * C) * C⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * K := by field_simp

set_option maxHeartbeats 1000000 in

theorem finite_masked_hgl
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (qS : Ideal (𝓞 F)) (𝓕 : QuadraticHeckeFamily F qS)
    (b : ℝ) (hb : 0 < b) :
    ∃ L : ℝ, 0 < L ∧ ∀ (X Y : ℝ) (u r : Finset (Ideal (𝓞 F)))
      (a ρ : Ideal (𝓞 F) → ℂ), 1 ≤ X → 1 ≤ Y →
      (∀ c ∈ u, Squarefree c ∧ c ⊔ qS = ⊤ ∧ (Ideal.absNorm c : ℝ) ≤ Y) →
      (∀ d ∈ r, Squarefree d ∧ d ⊔ qS = ⊤ ∧ (Ideal.absNorm d : ℝ) ≤ X) →
      (∀ d, ‖ρ d‖ ≤ 1) →
      (∑ d ∈ r, ‖ρ d * ∑ c ∈ u, a c * (𝓕.χ c) d‖ ^ 2) ≤
        L * (X * Y) ^ b * (X + Y) * ∑ c ∈ u, ‖a c‖ ^ 2 := by
  obtain ⟨L, hL, hbound⟩ := rm_hgl_oriented_masked F ζ12 hζ12 qS 𝓕 b hb
  refine ⟨L, hL, ?_⟩
  intro X Y u r a ρ hX hY hu hr hρ
  let z : Ideal (𝓞 F) →₀ ℂ := Finsupp.onFinset u (fun c => if c ∈ u then a c else 0)
    (by intro c hc; by_contra hn; simp [hn] at hc)
  have hz : z.support ⊆ u := Finsupp.support_onFinset_subset
  have hzc : ∀ c ∈ u, z c = a c := by intro c hc; simp [z, hc]
  have he (d) : ∑ c ∈ z.support, z c * (𝓕.χ c) d =
      ∑ c ∈ u, a c * (𝓕.χ c) d := by
    change z.sum (fun c w => w * (𝓕.χ c) d) = _
    rw [Finsupp.sum_of_support_subset z hz]
    · exact Finset.sum_congr rfl (fun c hc => by rw [hzc c hc])
    · intro c; simp
  have hm : ∑ c ∈ z.support, ‖z c‖ ^ 2 = ∑ c ∈ u, ‖a c‖ ^ 2 := by
    change z.sum (fun _ w => ‖w‖ ^ 2) = _
    rw [Finsupp.sum_of_support_subset z hz]
    · exact Finset.sum_congr rfl (fun c hc => by rw [hzc c hc])
    · intro c; simp
  have hb := hbound X Y z (fun d => d ∈ r) ρ hX hY
    (fun c hc => hu c (hz hc)) hρ
  rw [hm] at hb
  simp_rw [he] at hb
  have heq : (∑ᶠ d : Ideal (𝓞 F),
      if Squarefree d ∧ d ⊔ qS = ⊤ ∧ (Ideal.absNorm d : ℝ) ≤ X ∧ d ∈ r then
        ‖ρ d * ∑ c ∈ u, a c * (𝓕.χ c) d‖ ^ 2 else 0) =
      ∑ d ∈ r, ‖ρ d * ∑ c ∈ u, a c * (𝓕.χ c) d‖ ^ 2 := by
    rw [finsum_eq_sum_of_support_subset _ (s := r)]
    · apply Finset.sum_congr rfl
      intro d hd
      have hd' : Squarefree d ∧ d ⊔ qS = ⊤ ∧ (Ideal.absNorm d : ℝ) ≤ X ∧ d ∈ r :=
        ⟨(hr d hd).1, (hr d hd).2.1, (hr d hd).2.2, hd⟩
      rw [if_pos hd']
    · intro d hd
      by_contra hn
      have hn' : d ∉ r := hn
      simp [Function.mem_support, hn'] at hd
  rwa [heq] at hb

open RMFourierProfile
 theorem phased_coeff_sq_le (q : ℝ) (hq : 0 < q) (a p : ℂ)
    (ha : ‖a‖ ≤ 1) (hp : ‖p‖ = 1) :
    ‖a * Complex.ofReal (q ^ (-(1 / 2 : ℝ))) * p‖ ^ 2 ≤ q⁻¹ := by
  rw [norm_mul, norm_mul, hp, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hq.le _), mul_pow]
  have he : (q ^ (-(1 / 2 : ℝ))) ^ 2 = q⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num [Real.rpow_neg_one]
  rw [he]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ha2 (by positivity : 0 ≤ q⁻¹)

 theorem sqrt_hgl_dyadic (L H C D b : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hC : 0 < C) (hD : 0 < D) :
    Real.sqrt (L * ((2 * D) * (2 * C)) ^ b * (2 * D + 2 * C) * H) =
      Real.sqrt (L * 4 ^ b * 2 * H) * (D * C) ^ (b / 2) * Real.sqrt (D + C) := by
  have hprod : (2 * D) * (2 * C) = 4 * (D * C) := by ring
  rw [hprod, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ D*C)]
  have hs : (D * C) ^ b = ((D * C) ^ (b / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ D*C)]
    congr 1
    ring
  rw [hs]
  have he : L * (4 ^ b * ((D * C) ^ (b / 2)) ^ 2) * (2 * D + 2 * C) * H =
      (L * 4 ^ b * 2 * H) * ((D * C) ^ (b / 2)) ^ 2 * (D + C) := by ring
  rw [he, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (Real.rpow_nonneg (by positivity) _)]
set_option maxHeartbeats 1000000 in
theorem finite_row_column_phased_hgl
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (qS : Ideal (𝓞 F)) (𝓕 : QuadraticHeckeFamily F qS)
    (b : ℝ) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ (C D t : ℝ) (u r : Finset (Ideal (𝓞 F)))
      (lam ρ : Ideal (𝓞 F) → ℂ), 1 ≤ C → 1 ≤ D →
      (∀ c ∈ u, Squarefree c ∧ c ⊔ qS = ⊤ ∧ C ≤ (Ideal.absNorm c : ℝ) ∧
        (Ideal.absNorm c : ℝ) < 2 * C) →
      (∀ d ∈ r, Squarefree d ∧ d ⊔ qS = ⊤ ∧ D ≤ (Ideal.absNorm d : ℝ) ∧
        (Ideal.absNorm d : ℝ) < 2 * D) →
      (∀ c, ‖lam c‖ ≤ 1) → (∀ d, ‖ρ d‖ ≤ 1) →
      Real.sqrt (∑ d ∈ r, ‖ρ d * ∑ c ∈ u,
        (lam c * Complex.ofReal ((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ))) *
          normPhase t ((Ideal.absNorm c : ℝ) / C)) * (𝓕.χ c) d‖ ^ 2) ≤
      A * (D * C) ^ (b / 2) * Real.sqrt (D + C) := by
  obtain ⟨L, hL, hbound⟩ := finite_masked_hgl F ζ12 hζ12 qS 𝓕 b hb
  obtain ⟨H, hH, hmass⟩ := finite_dyadic_harmonic_bound F
  refine ⟨Real.sqrt (L * 4 ^ b * 2 * H), by positivity, ?_⟩
  intro C D t u r lam ρ hC hD hu hr hlam hρ
  have hCp : 0 < C := by linarith
  have hDp : 0 < D := by linarith
  let a : Ideal (𝓞 F) → ℂ := fun c => lam c *
    Complex.ofReal ((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ))) *
      normPhase t ((Ideal.absNorm c : ℝ) / C)
  have hms : ∑ c ∈ u, ‖a c‖ ^ 2 ≤ H := by
    apply le_trans _ (hmass C u hC (fun c hc => ⟨(hu c hc).2.2.1, (hu c hc).2.2.2⟩))
    apply Finset.sum_le_sum
    intro c hc
    apply phased_coeff_sq_le _ (hCp.trans_le (hu c hc).2.2.1) _ _ (hlam c)
    exact norm_normPhase _ _ (div_pos (hCp.trans_le (hu c hc).2.2.1) hCp)
  have hbnd := hbound (2 * D) (2 * C) u r a ρ (by linarith) (by linarith)
    (fun c hc => ⟨(hu c hc).1, (hu c hc).2.1, (hu c hc).2.2.2.le⟩)
    (fun d hd => ⟨(hr d hd).1, (hr d hd).2.1, (hr d hd).2.2.2.le⟩) hρ
  have hm' := mul_le_mul_of_nonneg_left hms
    (by positivity : 0 ≤ L * ((2 * D) * (2 * C)) ^ b * (2 * D + 2 * C))
  have hs := Real.sqrt_le_sqrt (hbnd.trans hm')
  rw [sqrt_hgl_dyadic L H C D b hL.le hH.le hCp hDp] at hs
  exact hs

 theorem exists_cutoff : ∃ ξ : ℝ → ℝ, IsCutoff ξ := by
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  let f : ContDiffBump (0 : ℝ) := ⟨3 * l, 4 * l, by positivity, by dsimp [l]; linarith [hl]⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_⟩
  intro x hx
  apply f.one_of_mem_closedBall
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by dsimp [f, l] at *; linarith [hx.1], by dsimp [f, l] at *; linarith [hx.2]⟩

 theorem min_decay_le_one (v : ℝ) (hv : 0 < v) :
    min (v ^ (1 / 8 : ℝ)) (v ^ (-1 : ℝ)) ≤ 1 := by
  by_cases h : v ≤ 1
  · exact (min_le_left _ _).trans (Real.rpow_le_one hv.le h (by norm_num))
  · exact (min_le_right _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (by norm_num))

set_option maxHeartbeats 1500000 in
theorem finite_profiled_hgl
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (qS : Ideal (𝓞 F)) (𝓕 : QuadraticHeckeFamily F qS)
    (J : Type) [Fintype J] (Φ : J → ℝ → ℂ) (hΦ : UniformLogBounds Φ)
    (b : ℝ) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ (j : J) (C D v : ℝ) (u r : Finset (Ideal (𝓞 F)))
      (lam ρ : Ideal (𝓞 F) → ℂ), 1 ≤ C → 1 ≤ D → 0 < v →
      (∀ c ∈ u, Squarefree c ∧ c ⊔ qS = ⊤ ∧ C ≤ (Ideal.absNorm c : ℝ) ∧
        (Ideal.absNorm c : ℝ) < 2 * C) →
      (∀ d ∈ r, Squarefree d ∧ d ⊔ qS = ⊤ ∧ D ≤ (Ideal.absNorm d : ℝ) ∧
        (Ideal.absNorm d : ℝ) < 2 * D) →
      (∀ c, ‖lam c‖ ≤ 1) → (∀ d, ‖ρ d‖ ≤ 1) →
      Real.sqrt (∑ d ∈ r, ‖ρ d * ∑ c ∈ u,
        lam c * Complex.ofReal ((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ))) *
          (𝓕.χ c) d * Φ j (v * ((Ideal.absNorm c : ℝ) / C) *
            ((Ideal.absNorm d : ℝ) / D) ^ (-2 : ℤ))‖ ^ 2) ≤
      A * (D * C) ^ (b / 2) * Real.sqrt (D + C) := by
  obtain ⟨ξ, hξ⟩ := exists_cutoff
  obtain ⟨K, hK, hk⟩ := uniform_fourier_l1 ξ hξ Φ hΦ 1 (by norm_num)
  obtain ⟨A, hA, ha⟩ := finite_row_column_phased_hgl F ζ12 hζ12 qS 𝓕 b hb
  refine ⟨K * A, mul_pos hK hA, ?_⟩
  intro j C D v u r lam ρ hC hD hv hu hr hlam hρ
  have hCp : 0 < C := by linarith
  have hDp : 0 < D := by linarith
  let W := FourierTransform.fourier (localizedProfile ξ (Φ j) v)
  let a : ↥u → ↥r → ℂ := fun c d => ρ d *
    (lam c * Complex.ofReal ((Ideal.absNorm c.val : ℝ) ^ (-(1 / 2 : ℝ))) * (𝓕.χ c) d)
  let P : ↥u → ↥r → ℂ := fun c d => Φ j (v * ((Ideal.absNorm c.val : ℝ) / C) *
    ((Ideal.absNorm d.val : ℝ) / D) ^ (-2 : ℤ))
  let cp : ℝ → ↥u → ℂ := fun t c => normPhase t ((Ideal.absNorm c.val : ℝ) / C)
  let rp : ℝ → ↥r → ℂ := fun t d => normPhase (-2 * t) ((Ideal.absNorm d.val : ℝ) / D)
  have hsep (c : ↥u) (d : ↥r) := dyadic_separation ξ hξ Φ hΦ j v C D
    (Ideal.absNorm c.val : ℝ) (Ideal.absNorm d.val : ℝ) hv hCp hDp
    ⟨(hu c c.property).2.2.1, (hu c c.property).2.2.2⟩
    ⟨(hr d d.property).2.2.1, (hr d d.property).2.2.2⟩
  have hp : ∀ c d, P c d = ∫ t, W t * cp t c * rp t d := by
    intro c d
    simpa only [P, W, cp, rp, zpow_neg, zpow_ofNat, div_eq_mul_inv] using (hsep c d).2
  have hpint : ∀ c d, Integrable (fun t => W t * cp t c * rp t d) :=
    fun c d => (hsep c d).1
  have hrp : ∀ t d, ‖rp t d‖ = 1 := by
    intro t d
    exact norm_normPhase _ _ (div_pos (hDp.trans_le (hr d d.property).2.2.1) hDp)
  have hphase : ∀ t, Real.sqrt (∑ d : ↥r, ‖∑ c : ↥u, a c d * cp t c‖ ^ 2) ≤
      A * (D * C) ^ (b / 2) * Real.sqrt (D + C) := by
    intro t
    have he : ∀ d : ↥r, (∑ c : ↥u, a c d * cp t c) = ρ d * ∑ c ∈ u,
        (lam c * Complex.ofReal ((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ))) *
          normPhase t ((Ideal.absNorm c : ℝ) / C)) * (𝓕.χ c) d := by
      intro d
      rw [← Finset.sum_coe_sort u, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      dsimp [a, cp]
      ring
    simp_rw [he]
    rw [Finset.sum_coe_sort r (fun d => ‖ρ d * ∑ c ∈ u,
      (lam c * Complex.ofReal ((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ))) *
        normPhase t ((Ideal.absNorm c : ℝ) / C)) * (𝓕.χ c) d‖ ^ 2)]
    exact ha C D t u r lam ρ hC hD hu hr hlam hρ
  have hh := finite_separated_sieve a P W cp rp
    (A * (D * C) ^ (b / 2) * Real.sqrt (D + C)) (hk j v hv).2.1 hpint hp hrp hphase
  have he : ∀ d : ↥r, (∑ c : ↥u, a c d * P c d) = ρ d * ∑ c ∈ u,
      lam c * Complex.ofReal ((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ))) *
        (𝓕.χ c) d * Φ j (v * ((Ideal.absNorm c : ℝ) / C) *
          ((Ideal.absNorm d.val : ℝ) / D) ^ (-2 : ℤ)) := by
    intro d
    rw [← Finset.sum_coe_sort u, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    dsimp [a, P]
    ring
  simp_rw [he] at hh
  rw [Finset.sum_coe_sort r (fun d => ‖ρ d * ∑ c ∈ u,
    lam c * Complex.ofReal ((Ideal.absNorm c : ℝ) ^ (-(1 / 2 : ℝ))) *
      (𝓕.χ c) d * Φ j (v * ((Ideal.absNorm c : ℝ) / C) *
        ((Ideal.absNorm d : ℝ) / D) ^ (-2 : ℤ))‖ ^ 2)] at hh
  apply hh.trans
  have hw : (∫ t, ‖W t‖) ≤ K :=
    (hk j v hv).2.2.trans (by
      have h := mul_le_mul_of_nonneg_left (min_decay_le_one v hv) hK.le
      rw [mul_one] at h
      exact h)
  calc
    (∫ t, ‖W t‖) * (A * (D * C) ^ (b / 2) * Real.sqrt (D + C)) ≤
      K * (A * (D * C) ^ (b / 2) * Real.sqrt (D + C)) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
    _ = K * A * (D * C) ^ (b / 2) * Real.sqrt (D + C) := by ring

end RMMaskedDyadic

end
end DedekindZetaZeroFree

end
