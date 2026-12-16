module

public import EllipticEpsteinPrimitive
public import EllipticGRHValue
public import EllipticClassNumberGRH
public import EllipticOrdinaryDeligne

@[expose] public section

/-! Astra 6.2. The exact one-sided class-number bridge follows from the
arithmetic residue of the actual root coefficients. The dyadic lattice proof
needs neither an ellipse area nor the full weighted class-number identity. -/

noncomputable section
namespace EllipticEpsteinResidue
open EllipticReducedKronecker EllipticGaussReduction EllipticEpsteinLattice
open EllipticEpsteinDyadic EllipticEpsteinPrimitive EllipticKroneckerRoots
open EllipticClassNumberGRH CharacterPhases
open Real Finset Set Filter
open scoped Classical Topology BigOperators LSeries.notation
set_option maxHeartbeats 4000000

theorem termReal (Δ : ℤ) (s : ℝ) (n : ℕ) :
    LSeries.term (coefficient Δ) (s:ℂ) n=(rootTerm Δ s n:ℂ) := by
  by_cases n0 : n=0
  · subst n
    simp [LSeries.term_def,rootTerm]
  rw [LSeries.term_def,if_neg n0,rootTerm,if_neg n0]
  simp only [coefficient,ArithmeticFunction.coe_mk,if_neg n0]
  change (Nat.card (ModRoots Δ n):ℂ)/(n:ℂ)^(s:ℂ)=
    ((Nat.card (ModRoots Δ n):ℝ)*(n:ℝ)^(-s):ℝ)
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,
    Real.rpow_neg (Nat.cast_nonneg n),Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast,div_eq_mul_inv]

theorem seriesReal (Δ : ℤ) (s : ℝ) :
    LSeries (coefficient Δ) (s:ℂ)=(rootEnergy Δ s:ℂ) := by
  unfold rootEnergy LSeries
  simpa only [Complex.ofReal_tsum] using tsum_congr (termReal Δ s)

theorem summableRoot {Δ : ℤ} (neg : Δ<0) (disc : Δ%4=0 ∨ Δ%4=1) {s : ℝ} (s1 : 1<s) :
    LSeriesSummable (coefficient Δ) (s:ℂ) := by
  have R := (rootToWeighted neg disc s1).1
  have C : Summable (fun n=>(rootTerm Δ s n:ℂ)) :=
    Complex.ofRealCLM.summable R
  exact C.congr (fun n=>(termReal Δ s n).symm)

def remainder (Δ : ℤ) : ℝ :=
  ∑q : ↥(finiteForms Δ),(weight q.1:ℝ)*(tail q.1/(1-smallRatio))

theorem finiteWeight (Δ : ℤ) :
    (∑q : ↥(finiteForms Δ),(weight q.1:ℝ))=(H Δ:ℝ) := by
  rw [H,Rat.cast_sum]
  change (∑q∈(finiteForms Δ).attach,(weight q.val:ℝ))=_
  exact sum_attach _ (fun q : Form=>(weight q:ℝ))

theorem rootUpper {Δ : ℤ} (neg : Δ<0) (disc : Δ%4=0 ∨ Δ%4=1) {s : ℝ} (s1 : 1<s)
    (s2 : s≤2) : (s-1)*rootEnergy Δ s≤
      (32/(sqrt (-(Δ:ℝ))*log 2))*(H Δ:ℝ)+(s-1)*remainder Δ := by
  let width := 32/(sqrt (-(Δ:ℝ))*log 2)
  have upper := mul_le_mul_of_nonneg_left (rootToWeighted neg disc s1).2
    (by linarith : 0≤s-1)
  have s3 (q : ↥(finiteForms Δ)) : (s-1)*energy q.1 s≤width+(s-1)*(tail q.1/(1-smallRatio)) := by
    have r := membership.mp q.2
    have h := residueUpper q.1 r.2.1 (r.1.trans_lt neg) s1 s2
    rwa [r.1] at h
  have p (q : ↥(finiteForms Δ)) : 0≤(weight q.1:ℝ) := by
    apply Rat.cast_nonneg.mpr
    unfold weight; split_ifs <;> norm_num
  calc
    _ ≤ (s-1)*(∑q : ↥(finiteForms Δ),(weight q.1:ℝ)*energy q.1 s) := upper
    _ = ∑q : ↥(finiteForms Δ),(weight q.1:ℝ)*((s-1)*energy q.1 s) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro _ _
      ring
    _ ≤ ∑q : ↥(finiteForms Δ),(weight q.1:ℝ)*(width+(s-1)*(tail q.1/(1-smallRatio))) :=
      sum_le_sum (fun q _=>mul_le_mul_of_nonneg_left (s3 q) (p q))
    _ = _ := by
      simp only [mul_add,sum_add_distrib,←sum_mul,finiteWeight,width,remainder]
      congr 1
      · ring
      · rw [mul_sum]
        apply sum_congr rfl
        intro _ _
        ring

theorem classFromResidue {Δ : ℤ} (neg : Δ<0) (disc : Δ%4=0 ∨ Δ%4=1)
    {limitValue : ℝ} (limit : Tendsto (fun s : ℝ=>(s-1)*rootEnergy Δ s) (𝓝[>] (1:ℝ)) (𝓝 limitValue)) :
    sqrt (-(Δ:ℝ))*log 2*limitValue/32≤(H Δ:ℝ) := by
  let K := 32/(sqrt (-(Δ:ℝ))*log 2)*(H Δ:ℝ)
  let f (s : ℝ) := K+(s-1)*remainder Δ
  have eq : f 1=K := by simp [f]
  have ft : Tendsto f (𝓝[>] (1:ℝ)) (𝓝 K) := by
    rw [←eq]
    exact (by fun_prop : Continuous f).continuousAt.continuousWithinAt
  have rel : ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ),(s-1)*rootEnergy Δ s≤f s := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1:ℝ)<2))]
      with s h lt
    exact rootUpper neg disc h (show s<2 from lt).le
  have last := le_of_tendsto_of_tendsto limit ft rel
  have l0 : 0<sqrt (-(Δ:ℝ))*log 2 := mul_pos
    (sqrt_pos.mpr (by exact_mod_cast (neg_pos.mpr neg))) (log_pos (by norm_num))
  dsimp only [K] at last
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<32)).mpr
  have main := mul_le_mul_of_nonneg_left last l0.le
  have eq' : (sqrt (-(Δ:ℝ))*log 2)*(32/(sqrt (-(Δ:ℝ))*log 2)*(H Δ:ℝ))=32*(H Δ:ℝ) := by
    let den := sqrt (-(Δ:ℝ))*log 2
    have den0 : den ≠ 0 := l0.ne'
    change den*(32/den*(H Δ:ℝ))=32*(H Δ:ℝ)
    rw [←mul_assoc, mul_comm den (32/den), div_mul_cancel₀ _ den0]
  rw [eq'] at main
  linarith only [main]

end EllipticEpsteinResidue

#print axioms EllipticEpsteinResidue.summableRoot
#print axioms EllipticEpsteinResidue.classFromResidue
