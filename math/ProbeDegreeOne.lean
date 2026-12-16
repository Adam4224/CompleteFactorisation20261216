module

public import ProbeLocalRepresentative
public import PublicAnchorGuards

@[expose] public section

/-! Astra 6.2. The actual root-indexed degree-one reductions of the kept
polynomial. A simple root extends across the integral closure using the
same conductor derivative as the square reconstruction. -/

noncomputable section
namespace ProbeDegreeOne
open Polynomial IsDedekindDomain PublicAnchorGuards
open scoped NumberField Classical

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime]

private theorem same_aeval (b : 𝓞 K) (r : ZMod p)
    (root : aeval r (minpoly ℤ b) = 0) (f g : ℤ[X]) (eq : aeval b f = aeval b g) :
    aeval r f = aeval r g := by
  have z : aeval b (f - g) = 0 := by rw [map_sub, eq, sub_self]
  exact sub_eq_zero.mp (by
    simpa only [map_sub] using
      aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd b.isIntegral z) root)

theorem simple_root_reduction (b : 𝓞 K) (r : ZMod p)
    (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤)
    (root : aeval r (minpoly ℤ b) = 0)
    (simple : aeval r (derivative (minpoly ℤ b)) ≠ 0) :
    ∃! φ : 𝓞 K →+* ZMod p, φ b = r := by
  let D := derivative (minpoly ℤ b)
  let δ := aeval b D
  let d := aeval r D
  have hn : d ≠ 0 := simple
  have represent (a : 𝓞 K) : ∃ f : ℤ[X], aeval b f = δ * a := by
    have h := FieldReconstruction.derivativeClears b a gen
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    exact h
  choose f hf using represent
  have atRoot (a : 𝓞 K) (q : ℤ[X]) (hq : aeval b q = δ * a) :
      aeval r (f a) = aeval r q :=
    same_aeval b r root _ _ ((hf a).trans hq.symm)
  let φ : 𝓞 K →+* ZMod p :=
    { toFun := fun a => aeval r (f a) / d
      map_one' := by
        change aeval r (f 1) / d = 1
        rw [atRoot 1 D (by change δ = δ * 1; rw [mul_one])]
        exact div_self hn
      map_zero' := by
        change aeval r (f 0) / d = 0
        rw [atRoot 0 0 (by rw [map_zero, mul_zero]), map_zero, zero_div]
      map_add' := by
        intro a c
        change aeval r (f (a + c)) / d = aeval r (f a) / d + aeval r (f c) / d
        rw [atRoot (a + c) (f a + f c) (by rw [map_add, hf, hf, mul_add]),
          map_add, add_div]
      map_mul' := by
        intro a c
        have eq : aeval r (f (a * c)) * d = aeval r (f a) * aeval r (f c) := by
          simp only [d, ← map_mul]
          apply same_aeval b r root
          rw [map_mul, map_mul, hf, hf, hf]
          change δ * (a * c) * δ = (δ * a) * (δ * c)
          ring
        field_simp [hn]
        exact eq }
  have φb : φ b = r := by
    change aeval r (f b) / d = r
    rw [atRoot b (D * X) (by rw [map_mul, aeval_X]), map_mul, aeval_X]
    change (d * r) / d = r
    field_simp
  refine ⟨φ, φb, ?_⟩
  intro ψ hψ
  ext a
  apply (eq_div_iff hn).mpr
  have hδ : ψ δ = d := by
    change ψ (aeval b D) = _
    rw [map_aeval, hψ]
  have q := congrArg ψ (hf a)
  rw [map_aeval, hψ, map_mul, hδ, mul_comm] at q
  exact q.symm

theorem reduction_surjective (φ : 𝓞 K →+* ZMod p) : Function.Surjective φ := by
  intro y
  exact ⟨(y.val : 𝓞 K), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem reduction_eq_of_ker_eq (φ ψ : 𝓞 K →+* ZMod p)
    (ker : RingHom.ker φ = RingHom.ker ψ) : φ = ψ := by
  ext a
  let n := (φ a).val
  have hφ : φ (a - (n : 𝓞 K)) = 0 := by
    rw [map_sub, map_natCast]
    change φ a - ((φ a).val : ZMod p) = 0
    rw [ZMod.natCast_zmod_val, sub_self]
  have hψ : ψ (a - (n : 𝓞 K)) = 0 := by
    change a - (n : 𝓞 K) ∈ RingHom.ker ψ
    rw [← ker]
    exact hφ
  rw [map_sub, map_natCast, sub_eq_zero] at hψ
  exact (ZMod.natCast_zmod_val _).symm.trans hψ.symm

def primeOfReduction (φ : 𝓞 K →+* ZMod p) : HeightOneSpectrum (𝓞 K) where
  asIdeal := RingHom.ker φ
  isPrime := RingHom.ker_isPrime φ
  ne_bot := by
    intro h
    have hp : (p : 𝓞 K) ∈ RingHom.ker φ := by
      change φ (p : 𝓞 K) = 0
      rw [map_natCast, ZMod.natCast_self]
    rw [h, Ideal.mem_bot] at hp
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp

theorem reduce_at_public_root (b : 𝓞 K) (f : ℤ[X]) (A : ℤ) (r : ZMod p)
    (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤)
    (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (unitA : (A : ZMod p) ≠ 0) (root : aeval r f = 0)
    (simple : aeval r (derivative f) ≠ 0) :
    ∃! φ : 𝓞 K →+* ZMod p, φ b = (A : ZMod p) * r := by
  have hA : IsUnit (A : ZMod p) := isUnit_iff_ne_zero.mpr unitA
  have scaledRoot := Polynomial.scaleRoots_eval₂_eq_zero (p := f) (s := A)
    (Int.castRingHom (ZMod p)) root
  change aeval ((A : ZMod p) * r) (f.scaleRoots A) = 0 at scaledRoot
  rw [scaled, map_mul, aeval_C] at scaledRoot
  have gRoot := hA.mul_left_cancel (scaledRoot.trans (mul_zero _).symm)
  have gSimple := fun h => simple ((scaled_derivative_zero A r scaled hA).mp h)
  exact simple_root_reduction b _ gen gRoot gSimple

theorem from_reduction (b : 𝓞 K) (f : ℤ[X]) (A : ℤ)
    (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (unitA : (A : ZMod p) ≠ 0) (φ : 𝓞 K →+* ZMod p) :
    aeval (φ b / (A : ZMod p)) f = 0 := by
  let r := φ b / (A : ZMod p)
  have scaledPoint : (A : ZMod p) * r = φ b := by
    dsimp [r]
    field_simp
  have gRoot : aeval (φ b) (minpoly ℤ b) = 0 := by
    rw [← PublicAnchorGuards.map_aeval, minpoly.aeval, map_zero]
  have h := Polynomial.scaleRoots_eval₂_mul (p := f) (Int.castRingHom (ZMod p)) r A
  change aeval ((A : ZMod p) * r) (f.scaleRoots A) =
    (A : ZMod p) ^ f.natDegree * aeval r f at h
  rw [scaledPoint, scaled, map_mul, gRoot, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ unitA)

theorem hits_of_inert_representative (b : 𝓞 K) (A : ℤ) {f : ℤ[X]}
    (P : SignedCertificates.Probe f) (φ : 𝓞 K →+* ZMod P.p)
    (root : φ b = (A : ZMod P.p) * P.r)
    (S : Set (HeightOneSpectrum (𝓞 K))) (c : PublicFieldSquares.SquareClass K)
    (support : c ∈ @selmerGroup (𝓞 K) _ _ K _ _ _ S 2)
    (good : letI : Fact P.p.Prime := ⟨P.prime⟩; primeOfReduction φ ∉ S)
    (inert : letI : Fact P.p.Prime := ⟨P.prime⟩;
      ∀ (a : 𝓞 K) (y : Kˣ), (y : K) = algebraMap (𝓞 K) K a →
        QuotientGroup.mk y = c → φ a ≠ 0 → P.symbol (φ a) = -1) :
    ProbeClassTest.Hits b A P c := by
  letI : Fact P.p.Prime := ⟨P.prime⟩
  obtain ⟨a, y, integral, same, primeUnit⟩ :=
    ProbeLocalRepresentative.integral_rep_of_supported (primeOfReduction φ) S c support good
  exact ⟨φ, root, a, y, integral, same, primeUnit, inert a y integral same primeUnit⟩

end ProbeDegreeOne

#print axioms ProbeDegreeOne.simple_root_reduction
#print axioms ProbeDegreeOne.reduce_at_public_root
#print axioms ProbeDegreeOne.from_reduction
#print axioms ProbeDegreeOne.hits_of_inert_representative
