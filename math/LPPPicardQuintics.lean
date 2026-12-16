module

public import LPPPicardFibres
public import CantorRawQuinticFibre
public import GuardedCantorRecognition

@[expose] public section

/-! Astra 6.2. Exact finite orbit weighting at the raw quintic endpoint
of LPP II. The two external arithmetic and geometric inputs are stated
on the actual quartic Picard quotient and actual raw-quintic orbits. -/
noncomputable section
namespace LPPPicardQuintics
open LPPActualPicard LPPPicardFibres LPPIntegralClass
open LPPIntegralAutomorphisms LPPWeilBox LPPWeilSupply
open CantorRawQuinticFibre CantorRawQuinticMass CantorPointCountBase
open scoped BigOperators Polynomial
set_option maxRecDepth 11000
set_option maxHeartbeats 5000000

variable {p : ℕ} {a b : ℤ}
variable [Fact p.Prime] [NeZero p] [Fact (1<p)]

def rootCount (p : ℕ) (a b : ℤ) : ℕ := Nat.card (RootUnit p a b)

def mass (R : Regular p a b) : ℝ := (Nat.card (PicStar R):ℝ)/(rootCount p a b:ℝ)

/-- Geometric realization in the proof of LPP II, Propositions 2.1,
2.2 and 8.2. A marked quintic is chosen for each polarized lattice.
The inverse implication on orbit equality comes from the marked
curve isomorphism, Torelli, and the polarized Deligne equivalence. -/
structure GeometricRealization (R : Regular p a b) (t : ℕ) where
  orbitOf : Pairs p a b → ↥(orbitClasses p t)
  exactOrbit : ∀ I J,orbitOf I=orbitOf J ↔ IntegralIso I.1 J.1
  stabilizer : ∀ I,Stabilizer (representative (orbitOf I)) ↪ Automorphism I.1

def rawEmbedding {R : Regular p a b} {t : ℕ} (G : GeometricRealization R t) :
    PicStar R ↪ ↥(orbitClasses p t) :=
  ⟨Quotient.lift G.orbitOf (fun I J h=>
      (G.exactOrbit I J).mpr ((isometry_iff_scale R.large R.box R.regular I.1 J.1).mpr h)),
   by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro I J h
    exact (actual_isomorphic R I J).mpr ((G.exactOrbit I J).mp h)⟩

theorem rawEmbedding_apply {R : Regular p a b} {t : ℕ} (G : GeometricRealization R t)
    (I : Pairs p a b) : rawEmbedding G (Quotient.mk (pairSetoid R) I)=G.orbitOf I := rfl

theorem rootPositive (R : Regular p a b) : 0<rootCount p a b := by
  haveI := finiteRootUnits R.large R.box R.regular
  letI : Nonempty (RootUnit p a b) := ⟨⟨1,⟨1,by decide,one_pow _⟩⟩⟩
  exact Nat.card_pos

private theorem cardAny (α : Type*) (F : Fintype α) :
    Nat.card α=@Fintype.card α F := @Nat.card_eq_fintype_card α F

theorem stabilizer_le {R : Regular p a b} {t : ℕ} (G : GeometricRealization R t)
    (c : PicStar R) :
    stabilizerSize (representative (rawEmbedding G c))≤rootCount p a b := by
  refine Quotient.inductionOn c ?_
  intro I
  haveI : Finite (Automorphism I.1) := finiteAutomorphisms R.large R.box R.regular I.1
  rw [rawEmbedding_apply]
  let f := representative (G.orbitOf I)
  change stabilizerSize f≤rootCount p a b
  have h : Nat.card (Stabilizer f)≤Nat.card (Automorphism I.1) :=
    Nat.card_le_card_of_injective (G.stabilizer I) (G.stabilizer I).injective
  have hcard : Nat.card (Automorphism I.1)=rootCount p a b :=
    weight_card R.large R.box R.regular I.1
  have source : Nat.card (Stabilizer f)=stabilizerSize f := by
    unfold stabilizerSize
    apply cardAny
  rw [←source,←hcard]
  exact h

theorem rawMultiplicity {R : Regular p a b} {t : ℕ} (G : GeometricRealization R t)
    (two : (2:ZMod p)≠0) :
    (p:ℝ)*((p:ℝ)-1)^2 * mass R ≤ ((orderFibre p t).card:ℝ) := by
  classical
  haveI : Finite (PicStar R) := Finite.of_injective (rawEmbedding G) (rawEmbedding G).injective
  letI : Fintype (PicStar R) := Fintype.ofFinite _
  let w (c : ↥(orbitClasses p t)) := 1/(stabilizerSize (representative c):ℝ)
  have sums : mass R ≤ ∑ c : ↥(orbitClasses p t),w c := by
    have le (c : PicStar R) : 1/(rootCount p a b:ℝ) ≤ w (rawEmbedding G c) := by
      apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (stabilizerPositive _))
      exact_mod_cast stabilizer_le G c
    calc
      _ = ∑ _c : PicStar R,1/(rootCount p a b:ℝ) := by
        simp [mass,Nat.card_eq_fintype_card,div_eq_mul_inv]
      _ ≤ ∑ c : PicStar R,w (rawEmbedding G c) := Finset.sum_le_sum (fun i _=>le i)
      _ = ∑ c ∈ Finset.univ.image (rawEmbedding G),w c := by
        rw [Finset.sum_image (fun x _ y _ he=>(rawEmbedding G).injective he)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _=>one_div_nonneg.mpr (Nat.cast_nonneg _))
  rw [exactWeight two t]
  exact mul_le_mul_of_nonneg_left sums (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

private theorem denominator_pos (large : 8100≤p) :
    0<(Real.log (p:ℝ))^2 * (Real.log (Real.log (p:ℝ)))^2 := by
  have bo : (8100:ℝ)≤p := by exact_mod_cast large
  have l1 : 1<Real.log (p:ℝ) := by
    have e : Real.exp 1<(p:ℝ) := by
      have bound : Real.exp 1<(3:ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
      linarith only [bound,bo]
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr e
  exact mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (Real.log_pos l1))

private theorem endpointPower (h : (0:ℝ)<p) :
    Real.exp (9*Real.log (p:ℝ)/2)=(p:ℝ)^4*Real.sqrt p := by
  rw [show 9*Real.log (p:ℝ)/2=(4:ℕ)*Real.log (p:ℝ)+Real.log (p:ℝ)/2 by push_cast;ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log h]
  have sq : (Real.exp (Real.log (p:ℝ)/2))^2=(p:ℝ) := by
    rw [←Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(Real.log (p:ℝ)/2)=Real.log (p:ℝ) by push_cast;ring,
      Real.exp_log h]
  have eq : Real.exp (Real.log (p:ℝ)/2)=Real.sqrt p := by
    have s := Real.sq_sqrt h.le
    have pp := Real.exp_pos (Real.log (p:ℝ)/2)
    have sp := Real.sqrt_nonneg (p:ℝ)
    have prod : (Real.exp (Real.log (p:ℝ)/2)-Real.sqrt p)*
        (Real.exp (Real.log (p:ℝ)/2)+Real.sqrt p)=0 := by nlinarith only [sq,s]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (add_pos_of_pos_of_nonneg pp sp).ne')
  rw [eq]

theorem published_constant {R : Regular p a b} {t : ℕ} (G : GeometricRealization R t)
    (two : (2:ZMod p)≠0)
    (density : 4*(p:ℝ)*Real.sqrt p/(95000*(Real.log (p:ℝ))^2*
      (Real.log (Real.log (p:ℝ)))^2) ≤ mass R) :
    GuardedCantorRecognition.multiplicity p≤((orderFibre p t).card:ℝ) := by
  have bo : (8100:ℝ)≤p := by exact_mod_cast R.large
  have pp : (0:ℝ)<p := by linarith
  have ls := denominator_pos R.large
  have fac : (95000:ℝ)*(p:ℝ)^2≤96000*((p:ℝ)-1)^2 := by
    have comp : (999/1000:ℝ)*p≤(p:ℝ)-1 := by linarith
    have square := mul_le_mul comp comp (by positivity : 0≤(999/1000:ℝ)*p)
      (by linarith : 0≤(p:ℝ)-1)
    nlinarith only [square,sq_nonneg (p:ℝ)]
  have mult : 95000*((p:ℝ)^4*Real.sqrt p)≤
      24000*((p:ℝ)*((p:ℝ)-1)^2*(4*(p:ℝ)*Real.sqrt p)) := by
    have hh := mul_le_mul_of_nonneg_right fac (show 0≤(p:ℝ)^2*Real.sqrt p by positivity)
    nlinarith only [hh]
  calc
    GuardedCantorRecognition.multiplicity p ≤ (p:ℝ)*((p:ℝ)-1)^2*
        (4*(p:ℝ)*Real.sqrt p/(95000*(Real.log (p:ℝ))^2*(Real.log (Real.log (p:ℝ)))^2)) := by
      unfold GuardedCantorRecognition.multiplicity
      rw [endpointPower pp]
      let l := (Real.log (p:ℝ))^2 * (Real.log (Real.log (p:ℝ)))^2
      rw [show (24000:ℝ)*(Real.log (p:ℝ))^2*(Real.log (Real.log (p:ℝ)))^2=24000*l by dsimp [l];ring,
        show (95000:ℝ)*(Real.log (p:ℝ))^2*(Real.log (Real.log (p:ℝ)))^2=95000*l by dsimp [l];ring,
        ←mul_div_assoc]
      apply (div_le_div_iff₀ (mul_pos (by norm_num) ls) (mul_pos (by norm_num) ls)).mpr
      convert mul_le_mul_of_nonneg_right mult ls.le using 1 <;> (try dsimp only [l]) <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left density
      (mul_nonneg pp.le (sq_nonneg _))).trans (rawMultiplicity G two)

end LPPPicardQuintics

set_option linter.hashCommand false in
#print axioms LPPPicardQuintics.rawMultiplicity
set_option linter.hashCommand false in
#print axioms LPPPicardQuintics.published_constant
