module

public import PublicIdealParity
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Signed public rows and prime-field probe parities. -/
open NumberField Polynomial IsDedekindDomain
open scoped NumberField Classical
namespace SignedCertificates

variable {ι : Type*}

noncomputable def atom (A a b : ℤ) : ℤ[X] := C (A*a)-C b*X

noncomputable def side (I : Finset ι) (A : ℤ) (a b : ι → ℤ) (positive : ι → Bool)
    (mult : ι → ℕ) : ℤ[X] :=
  ∏ i ∈ I,(if positive i then atom A (a i) (b i) else C A)^(mult i)

noncomputable def total (I : Finset ι) (A : ℤ) (a b : ι → ℤ) (mult : ι → ℕ) : ℤ[X] :=
  ∏ i ∈ I,(C A * atom A (a i) (b i))^(mult i)

/-- Clearing positive and negative occurrences gives the same total
polynomial for every assignment of signs. -/
theorem sides (I : Finset ι) (A : ℤ) (a b : ι → ℤ) (pos : ι → Bool) (m : ι → ℕ) :
    side I A a b pos m * side I A a b (fun i => !pos i) m = total I A a b m := by
  rw [side,side,← Finset.prod_mul_distrib,total]
  apply Finset.prod_congr rfl
  intro i _
  cases h : pos i <;> simp [h,mul_pow,mul_comm]

theorem evalTotal {R : Type*} [CommRing R] (I : Finset ι) (A : ℤ) (a b : ι → ℤ)
    (m : ι → ℕ) (x : R) :
    aeval x (total I A a b m) = ∏ i ∈ I, ((A:R)*((A:R)*(a i:R)-(b i:R)*x))^(m i) := by
  simp only [total,atom,map_prod,map_pow,map_mul,map_sub,aeval_C,aeval_X,
    Int.coe_castRingHom,eq_intCast,Int.cast_mul,map_intCast]

/-- One actual prime/root probe. All its parity bits are computed from the
quadratic character of the primitive public slope. -/
theorem cleanProbe (p : ℕ) [Fact p.Prime] (r : ZMod p) (I : Finset ι) (A : ℤ)
    (a b : ι → ℤ) (m : ι → ℕ) (hA : (A:ZMod p)≠0)
    (units : ∀ i ∈ I, (a i:ZMod p)-(b i:ZMod p)*r≠0)
    (even : Even (∑ i ∈ I, if quadraticChar (ZMod p) ((a i:ZMod p)-(b i:ZMod p)*r) = -1
      then m i else 0)) :
    quadraticChar (ZMod p) (aeval ((A:ZMod p)*r) (total I A a b m))=1 := by
  let χ := quadraticChar (ZMod p)
  let x (i : ι) := (a i:ZMod p)-(b i:ZMod p)*r
  let e (i : ι) := if χ (x i) = -1 then m i else 0
  rw [evalTotal,map_prod]
  have atI (i : ι) (hi : i ∈ I) :
      χ (((A:ZMod p)*((A:ZMod p)*(a i:ZMod p)-(b i:ZMod p)*((A:ZMod p)*r)))^(m i)) =
      (-1:ℤ)^(e i) := by
    have idn : (A:ZMod p)*((A:ZMod p)*(a i:ZMod p)-(b i:ZMod p)*((A:ZMod p)*r)) =
        (A:ZMod p)^2*x i := by dsimp only [x]; ring
    rw [idn,map_pow,map_mul,quadraticChar_sq_one' hA,one_mul]
    rcases quadraticChar_dichotomy (units i hi) with h | h
    · change χ (x i)=1 at h
      simp [e,h]
    · change χ (x i) = -1 at h
      simp [e,h]
  calc
    _ = ∏ i ∈ I, (-1:ℤ)^(e i) := Finset.prod_congr rfl atI
    _ = (-1:ℤ)^(∑ i ∈ I,e i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = 1 := even.neg_one_pow


structure Probe (f : ℤ[X]) where
  p : ℕ
  prime : p.Prime
  r : ZMod p
  root : aeval r f=0

noncomputable def Probe.symbol {f : ℤ[X]} (P : Probe f) (x : ZMod P.p) : ℤ :=
  letI : Fact P.p.Prime := ⟨P.prime⟩
  quadraticChar (ZMod P.p) x

variable {K : Type*} [Field K] [NumberField K] {J : Type*}

/-- Simultaneous separation, restricted to polynomial representatives that
are units at every probe. This predicate is fixed before any row is chosen. -/
def Usable (beta : 𝓞 K) (f : ℤ[X]) (A : ℤ) (keep : ℕ → Prop) (P : J → Probe f) : Prop :=
  ∀ (h : ℤ[X]) (t : Kˣ), (t:K)=algebraMap (𝓞 K) K (aeval beta h) →
    QuotientGroup.mk t ∈ @selmerGroup (𝓞 K) _ _ K _ _ _ (PublicIdealParity.badPlaces K (minpoly ℤ beta) A keep) 2 →
    (∀ j, aeval ((A:ZMod (P j).p)*(P j).r) h≠0) →
    (QuotientGroup.mk t : PublicFieldSquares.SquareClass K) ≠ 1 →
    ∃ j, (P j).symbol (aeval ((A:ZMod (P j).p)*(P j).r) h) = -1

theorem nonzeroInField (beta : 𝓞 K) {N : ℕ} (r : ZMod N) (root : aeval r (minpoly ℤ beta)=0)
    (h : ℤ[X]) (nz : aeval r h≠0) : algebraMap (𝓞 K) K (aeval beta h)≠0 := by
  intro hz
  have z := (RingOfIntegers.coe_eq_zero_iff.mp hz)
  exact nz (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd beta.isIntegral z) root)

/-- Existence of an integer polynomial certificate from numerical
prime/root and probe parity columns of the actual signed atoms. -/
theorem selected (I : Finset ι) (beta : 𝓞 K) (f : ℤ[X]) (A : ℤ) (a b : ι → ℤ)
    (pos : ι → Bool) (m : ι → ℕ) (d : ℕ) (hA : A≠0)
    (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K beta}=⊤)
    (degF : f.natDegree=d+1) (degG : (minpoly ℤ beta).natDegree=d+1)
    (form : f.scaleRoots A=C A*minpoly ℤ beta) (prim : ∀ i ∈ I, IsCoprime (a i) (b i))
    (nb : ∀ i ∈ I,b i≠0) (nf : ∀ i ∈ I,(f.scaleRoots (b i)).eval (a i)≠0)
    (keep : ℕ → Prop)
    (idealCols : ∀ (p : ℕ) [Fact p.Prime], PublicIdealParity.goodPrime (minpoly ℤ beta) A p → keep p →
      ∀ r : ZMod p, Even (∑ i ∈ I, if IdealLabels.slopeLabel (a i) (b i) r
        then (((f.scaleRoots (b i)).eval (a i)).natAbs.factorization p)*m i else 0))
    (P : J → Probe f) (usable : Usable beta f A keep P)
    (probeA : ∀ j,(A:ZMod (P j).p)≠0)
    (probeUnits : ∀ j i, i∈I → (a i:ZMod (P j).p)-(b i:ZMod (P j).p)*(P j).r≠0)
    (probeCols : ∀ j, Even (∑ i ∈ I, if (P j).symbol ((a i:ZMod (P j).p)-(b i:ZMod (P j).p)*(P j).r) = -1
      then m i else 0))
    (N : ℕ) [Nontrivial (ZMod N)] (r : ZMod N) (root : aeval r (minpoly ℤ beta)=0)
    (derUnit : IsUnit (aeval r (derivative (minpoly ℤ beta)))) :
    let u := side I A a b pos m
    let v := side I A a b (fun i => !pos i) m
    IsUnit (aeval r u) → IsUnit (aeval r v) →
    ∃ p : ℤ[X], minpoly ℤ beta ∣ p^2-(derivative (minpoly ℤ beta))^2*u*v ∧
      (aeval r p*(aeval r (derivative (minpoly ℤ beta)))⁻¹*(aeval r v)⁻¹)^2 =
        aeval r u*(aeval r v)⁻¹ := by
  intro u v hu hv
  let t := total I A a b m
  have uv : u*v=t := sides I A a b pos m
  have ht : IsUnit (aeval r t) := by rw [← uv,map_mul]; exact hu.mul hv
  let T := Units.mk0 _ (nonzeroInField beta r root t ht.ne_zero)
  have hs := PublicIdealParity.supportFromColumns I beta f A a b m d hA degF degG form prim nb nf keep
    idealCols T (by change algebraMap (𝓞 K) K (aeval beta t)=_; rw [evalTotal]; rfl)
  have clean (j : J) : (P j).symbol (aeval ((A:ZMod (P j).p)*(P j).r) t)=1 := by
    letI : Fact (P j).p.Prime := ⟨(P j).prime⟩
    exact cleanProbe _ _ I A a b m (probeA j) (probeUnits j) (probeCols j)
  have good (j : J) : aeval ((A:ZMod (P j).p)*(P j).r) t≠0 := by
    intro hz
    have h := clean j
    rw [hz] at h
    letI : Fact (P j).p.Prime := ⟨(P j).prime⟩
    exact zero_ne_one ((quadraticChar_zero (F:=ZMod (P j).p)).symm.trans h)
  have trivial : (QuotientGroup.mk T : PublicFieldSquares.SquareClass K)=1 := by
    by_contra hn
    obtain ⟨j,h⟩ := usable t T rfl hs good hn
    rw [clean] at h
    norm_num at h
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff T).mp trivial
  have hw' := congrArg Units.val (show w^2=T from hw)
  change (w:K)^2=algebraMap (𝓞 K) K (aeval beta t) at hw'
  rw [← uv,map_mul,map_mul] at hw'
  have vn := nonzeroInField beta r root v hv.ne_zero
  apply FieldReconstruction.certificate beta u v N r gen _ root derUnit hv
  refine ⟨(w:K)/algebraMap (𝓞 K) K (aeval beta v),?_⟩
  rw [div_pow,hw']; field_simp

#print axioms selected

#print axioms cleanProbe
#print axioms sides
end SignedCertificates
