module

public import BitGenusRealCMPlaces
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Astra 6.2. Read the actual rank-one regulators as weighted place
logarithms and compare the embedded real fundamental unit. -/
noncomputable section
namespace BitGenusRealRankOneRegulator

open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.Units (logEmbedding)
open LPPActualClassNumber LPPActualPicard LPPWeilFieldModel LPPWeilBox
open LPPQuarticRealSubfield LPPTraceField LPPCMMajorOrder BitGenusRealCMPlaces
open scoped BigOperators Classical Polynomial
open LPPActualClassNumber (places)
set_option maxHeartbeats 11000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 255
set_option autoImplicit false

section General
variable (K : Type*) [Field K] [NumberField K]

def indexOfRankOne (rankOne : Units.rank K=1) : Fin (Units.rank K) := ⟨0,by omega⟩

def generator (rankOne : Units.rank K=1) : (𝓞 K)ˣ := Units.fundSystem K (indexOfRankOne K rankOne)

theorem abs_component_at (rankOne : Units.rank K=1) (u : (𝓞 K)ˣ)
    (v : {v : InfinitePlace K // v≠w₀}) (w : InfinitePlace K) :
    |logEmbedding K (Additive.ofMul u) v| = |(mult w:ℝ)*Real.log (w u)| := by
  let e := (places K).trans (finCongr rankOne)
  letI : Subsingleton {v : InfinitePlace K // v≠w₀} := ⟨fun x y=>e.injective (Subsingleton.elim _ _)⟩
  by_cases eq : w=w₀
  · subst w
    have sum := sum_logEmbedding_component u
    have sole : (∑ x, logEmbedding K (Additive.ofMul u) x)=logEmbedding K (Additive.ofMul u) v := by
      classical
      apply Finset.sum_eq_single v
      · intro x _ ne
        exact (ne (Subsingleton.elim _ _)).elim
      · simp
    rw [sole] at sum
    rw [sum,neg_mul,abs_neg]
  · have ev : v=⟨w,eq⟩ := Subsingleton.elim _ _
    rw [ev,logEmbedding_component]

theorem regulator_at (rankOne : Units.rank K=1) (w : InfinitePlace K) :
    regulator K = |(mult w:ℝ)*Real.log (w (generator K rankOne))| := by
  letI : Unique (Fin (Units.rank K)) := (finCongr rankOne).unique
  let i := indexOfRankOne K rankOne
  let v := (places K).symm i
  have idef : (default : Fin (Units.rank K))=i := Subsingleton.elim _ _
  change |(Matrix.of fun i j : Fin (Units.rank K) =>
    logEmbedding K (Additive.ofMul (Units.fundSystem K j)) ((places K).symm i)).det| = _
  rw [Matrix.det_unique]
  simp only [Matrix.of_apply, idef]
  exact abs_component_at K rankOne (generator K rankOne) v w

theorem decompose (rankOne : Units.rank K=1) (u : (𝓞 K)ˣ) :
    ∃ ζ : Units.torsion K, ∃ n : ℤ, u=(ζ:(𝓞 K)ˣ)*(generator K rankOne)^n := by
  letI : Unique (Fin (Units.rank K)) := (finCongr rankOne).unique
  obtain ⟨⟨ζ,e⟩,eq⟩ := (Units.exist_unique_eq_mul_prod K u).exists
  rw [Fintype.prod_unique] at eq
  rw [show (default:Fin (Units.rank K))=indexOfRankOne K rankOne from Subsingleton.elim _ _] at eq
  exact ⟨ζ,e (indexOfRankOne K rankOne),eq⟩

theorem component_decompose (rankOne : Units.rank K=1) (ζ : Units.torsion K) (n : ℤ)
    (w : {w : InfinitePlace K // w≠w₀}) :
    |logEmbedding K (Additive.ofMul ((ζ:(𝓞 K)ˣ)*(generator K rankOne)^n)) w| =
      (n.natAbs:ℝ)*regulator K := by
  have tors : logEmbedding K (Additive.ofMul (ζ:(𝓞 K)ˣ))=0 := logEmbedding_eq_zero_iff.mpr ζ.property
  have add : Additive.ofMul ((ζ:(𝓞 K)ˣ)*(generator K rankOne)^n) =
      Additive.ofMul (ζ:(𝓞 K)ˣ)+n • Additive.ofMul (generator K rankOne) := rfl
  change |logEmbedding K (Additive.ofMul ((ζ:(𝓞 K)ˣ)*(generator K rankOne)^n)) w| = _
  rw [add,map_add,map_zsmul,tors,zero_add]
  change |n • (logEmbedding K (Additive.ofMul (generator K rankOne)) w)| = _
  rw [zsmul_eq_mul,abs_mul,←Int.cast_abs,←Nat.cast_natAbs]
  rw [regulator_at K rankOne w.val,logEmbedding_component]

theorem absolute_log_decompose (rankOne : Units.rank K=1) (ζ : Units.torsion K) (n : ℤ)
    (w : InfinitePlace K) :
    |(mult w:ℝ)*Real.log (w ((ζ:(𝓞 K)ˣ)*(generator K rankOne)^n))| =
      (n.natAbs:ℝ)*regulator K := by
  let v := (places K).symm (indexOfRankOne K rankOne)
  have h := (abs_component_at K rankOne ((ζ:(𝓞 K)ˣ)*(generator K rankOne)^n) v w).symm.trans
    (component_decompose K rankOne ζ n v)
  simpa only [NumberField.Units.coe_mul,NumberField.Units.coe_zpow] using h

theorem regulator_pos (rankOne : Units.rank K=1) : 0<regulator K := by
  let i := indexOfRankOne K rankOne
  let v := (places K).symm i
  rw [regulator_at K rankOne v.val,←logEmbedding_component (generator K rankOne) v]
  apply abs_pos.mpr
  intro zero
  have z : logEmbedding K (Additive.ofMul (generator K rankOne))=0 := by
    letI : Unique {w : InfinitePlace K // w≠w₀} := ((places K).trans (finCongr rankOne)).unique
    funext w
    rw [show w=v from Subsingleton.elim _ _]
    exact zero
  change logEmbedding K (Additive.ofMul (Units.fundSystem K i)) = 0 at z
  rw [Units.logEmbedding_fundSystem] at z
  exact ((Units.basisUnitLattice K).ne_zero i) (Subtype.ext z)

end General

end BitGenusRealRankOneRegulator

set_option linter.hashCommand false in
#print axioms BitGenusRealRankOneRegulator.absolute_log_decompose
