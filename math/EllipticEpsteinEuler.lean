module

public import EllipticEpsteinResidue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

@[expose] public section

/-! Astra 6.2. Euler products for the checked root coefficients and the
right-hand residue from exact data factors. -/

noncomputable section
namespace EllipticEpsteinEuler
open EllipticEpsteinResidue EllipticEpsteinPrimitive EllipticKroneckerRoots
open CharacterPhases Complex Real Finset Set Filter
open scoped BigOperators Classical Topology LSeries.notation
set_option maxHeartbeats 5600000
set_option maxRecDepth 8000

def conductorPrimes (f : ℕ) : Finset Nat.Primes :=
  f.primeFactors.attach.map ⟨fun p=>⟨p.1,Nat.prime_of_mem_primeFactors p.2⟩,
    by intro a b h; exact Subtype.ext (congrArg (fun r : Nat.Primes=>r.1) h)⟩

def rootFactor (Δ : ℤ) (s : ℝ) (p : Nat.Primes) : ℂ :=
  ∑'k : ℕ,LSeries.term (coefficient Δ) (s:ℂ) (p.1^k)

def zetaFactor (s : ℝ) (p : Nat.Primes) : ℂ := (1-(p.1:ℂ)^(-(s:ℂ)))⁻¹

def characterFactor {m : ℕ} (χ : Character m) (s : ℝ) (p : Nat.Primes) : ℂ :=
  (1-χ (p.1:ZMod m)*(p.1:ℂ)^(-(s:ℂ)))⁻¹

/-- Exact data comparison at each prime, with a finite conductor correction.
The limiting corrections are real and at least one. All factors involve the
actual root count at each prime power. -/
structure LocalFactors {m : ℕ} (Δ : ℤ) (f : ℕ) (χ : Character m) where
  correction : Nat.Primes → ℝ → ℂ
  limitValue : Nat.Primes → ℝ
  each : ∀ s : ℝ,1<s → ∀p : Nat.Primes,
    rootFactor Δ s p*zetaFactor (2*s) p =
      zetaFactor s p*characterFactor χ s p*
        (if p∈conductorPrimes f then correction p s else 1)
  tends : ∀p∈conductorPrimes f,Tendsto (correction p) (𝓝[>] (1:ℝ)) (𝓝 (limitValue p:ℂ))
  lower : ∀p∈conductorPrimes f,1≤limitValue p

private theorem coefficientMul (Δ : ℤ) (s : ℝ) {a b : ℕ} (cop : a.Coprime b) :
    LSeries.term (coefficient Δ) (s:ℂ) (a*b)=
      LSeries.term (coefficient Δ) (s:ℂ) a*LSeries.term (coefficient Δ) (s:ℂ) b := by
  simp only [termReal,←Complex.ofReal_mul]
  congr 1
  have ar := (mulCoefficient Δ).2 cop
  by_cases a0 : a=0
  · subst a
    simp [rootTerm]
  by_cases b0 : b=0
  · subst b
    simp [rootTerm]
  have ab0 : a*b≠0 := Nat.mul_ne_zero a0 b0
  change (if a*b=0 then 0 else (Nat.card (ModRoots Δ (a*b)):ℂ))=
      (if a=0 then 0 else (Nat.card (ModRoots Δ a):ℂ))*(if b=0 then 0 else (Nat.card (ModRoots Δ b):ℂ)) at ar
  simp only [if_neg ab0,if_neg a0,if_neg b0] at ar
  have counts : (Nat.card (ModRoots Δ (a*b)):ℝ)=
      (Nat.card (ModRoots Δ a):ℝ)*(Nat.card (ModRoots Δ b):ℝ) := by exact_mod_cast ar
  simp only [rootTerm,if_neg ab0,if_neg a0,if_neg b0,Nat.cast_mul,counts]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

theorem rootProduct {Δ : ℤ} (neg : Δ<0) (disc : Δ%4=0 ∨ Δ%4=1) {s : ℝ} (s1 : 1<s) :
    HasProd (rootFactor Δ s) (LSeries (coefficient Δ) (s:ℂ)) := by
  change HasProd (fun p : Nat.Primes=>∑' k,LSeries.term (coefficient Δ) (s:ℂ) (p.1^k))
    (∑' n,LSeries.term (coefficient Δ) (s:ℂ) n)
  apply EulerProduct.eulerProduct_hasProd
  · rw [LSeries.term_def,if_neg one_ne_zero]
    simp only [Nat.cast_one,one_cpow,div_one]
    exact (mulCoefficient Δ).1
  · exact fun c=>coefficientMul Δ s c
  · exact (summableRoot neg disc s1).norm
  · rw [LSeries.term_def,if_pos rfl]

theorem factorIdentity {Δ : ℤ} (neg : Δ<0) (disc : Δ%4=0 ∨ Δ%4=1)
    {m f : ℕ} {χ : Character m} (data : LocalFactors Δ f χ) {s : ℝ} (s1 : 1<s) :
    LSeries (coefficient Δ) (s:ℂ)*riemannZeta ((2*s:ℝ):ℂ)=
      riemannZeta (s:ℂ)*LSeries (fun n : ℕ=>χ (n:ZMod m)) (s:ℂ)*
        (∏p∈conductorPrimes f,data.correction p s) := by
  let c (p : Nat.Primes) := if p∈conductorPrimes f then data.correction p s else 1
  have st : 1<(s:ℂ).re := by simpa only [Complex.ofReal_re] using s1
  have tt : 1<((2*s:ℝ):ℂ).re := by rw [Complex.ofReal_re]; linarith
  have A := (rootProduct neg disc s1).mul (riemannZeta_eulerProduct_hasProd tt)
  have pb : HasProd c (∏ p ∈ conductorPrimes f, c p) :=
    hasProd_prod_of_ne_finset_one (s:=conductorPrimes f) (f:=c)
    (fun p h=>if_neg h)
  have same : (∏p∈conductorPrimes f,c p)=(∏p∈conductorPrimes f,data.correction p s) :=
    prod_congr rfl (fun p h=>if_pos h)
  rw [same] at pb
  have Z := (riemannZeta_eulerProduct_hasProd st).mul (DirichletCharacter.LSeries_eulerProduct_hasProd χ st)
  have B := Z.mul pb
  apply HasProd.unique A
  convert B using 1
  ext p
  exact data.each s s1 p

private theorem zetaTwoNorm : 0<‖riemannZeta (2:ℂ)‖ ∧ ‖riemannZeta (2:ℂ)‖≤2 := by
  rw [riemannZeta_two,show (π:ℂ)^2/6=((π^2/6:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (by positivity)]
  refine ⟨by positivity,?_⟩
  have h : Real.pi≤(22/7:ℝ) := Real.pi_lt_d4.le.trans (by norm_num)
  have p := pow_le_pow_left₀ Real.pi_pos.le h 2
  norm_num at p
  linarith only [p]

theorem rightResidue {Δ : ℤ} (neg : Δ<0) (disc : Δ%4=0 ∨ Δ%4=1) {m f : ℕ}
    (m0 : 0<m) {χ : Character m} (non : χ≠1) (data : LocalFactors Δ f χ) :
    ∃ value : ℝ, ‖CharacterAbel.continued χ 1‖/2≤value ∧
      Tendsto (fun s : ℝ=>(s-1)*rootEnergy Δ s) (𝓝[>] (1:ℝ)) (𝓝 value) := by
  let t := 𝓝[>] (1:ℝ)
  have cast : Tendsto (fun s : ℝ=>(s:ℂ)) t (𝓝 (1:ℂ)) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : t ≤ 𝓝 (1:ℝ))
  have zr : ZetaAbel.continued 1=1 := by simp [ZetaAbel.continued]
  have z : Tendsto (fun s : ℝ=>ZetaAbel.continued (s:ℂ)) t (𝓝 (1:ℂ)) := by
    rw [←zr]
    exact (ZetaAbel.regular (by norm_num : 0<(1:ℂ).re)).continuousAt.tendsto.comp cast
  have ch : Tendsto (fun s : ℝ=>CharacterAbel.continued χ (s:ℂ)) t
      (𝓝 (CharacterAbel.continued χ 1)) :=
    (CharacterAbel.regular m0 χ non (by norm_num : 0<(1:ℂ).re)).continuousAt.tendsto.comp cast
  have cast2 : Tendsto (fun s : ℝ=>((2*s:ℝ):ℂ)) t (𝓝 (2:ℂ)) := by
    have e : Tendsto (fun _ : ℝ=>(2:ℂ)) t (𝓝 (2:ℂ)) := tendsto_const_nhds
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_one] using e.mul cast
  have z2 : Tendsto (fun s : ℝ=>riemannZeta ((2*s:ℝ):ℂ)) t (𝓝 (riemannZeta 2)) :=
    (differentiableAt_riemannZeta (by norm_num : (2:ℂ)≠1)).continuousAt.tendsto.comp cast2
  let P (s : ℝ) : ℂ := ∏p∈conductorPrimes f,data.correction p s
  let c : ℝ := ∏p∈conductorPrimes f,data.limitValue p
  have cp : (1:ℝ)≤c := calc
    _ = ∏ _p∈conductorPrimes f,(1:ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _=>zero_le_one) data.lower
  have approx : Tendsto P t (𝓝 (c:ℂ)) := by
    simpa only [c,Complex.ofReal_prod] using tendsto_finsetProd (conductorPrimes f) data.tends
  let V : ℂ := CharacterAbel.continued χ 1*(c:ℂ)/(riemannZeta 2)
  have zne : riemannZeta (2:ℂ)≠0 := norm_pos_iff.mp zetaTwoNorm.1
  let canon (s : ℝ) := ZetaAbel.continued (s:ℂ)*CharacterAbel.continued χ (s:ℂ)*P s/
    riemannZeta ((2*s:ℝ):ℂ)
  have lim : Tendsto (fun s=>‖canon s‖) t (𝓝 ‖V‖) := by
    have h := ((z.mul ch).mul approx).div z2 zne
    simpa only [V,canon,one_mul,Pi.div_apply,Pi.mul_apply] using h.norm
  have approxRoot : (fun s : ℝ=>‖canon s‖) =ᶠ[t] (fun s=>(s-1)*rootEnergy Δ s) := by
    filter_upwards [show ∀ᶠ s : ℝ in t,s∈Ioi (1:ℝ) from self_mem_nhdsWithin] with s hs
    have s1 : 1<s := hs
    have st : 1<(s:ℂ).re := by simpa only [Complex.ofReal_re] using s1
    have tt : 1<((2*s:ℝ):ℂ).re := by rw [Complex.ofReal_re]; linarith
    have F := factorIdentity neg disc data s1
    rw [seriesReal,←CharacterAbel.agrees m0 χ st] at F
    have zN := riemannZeta_ne_zero_of_one_lt_re tt
    have id : canon s=((s-1)*rootEnergy Δ s:ℝ) := by
      apply (div_eq_iff zN).mpr
      rw [ZetaAbel.right st,show (s:ℂ)-1=((s-1:ℝ):ℂ) by push_cast; rfl]
      rw [show (((s-1)*rootEnergy Δ s:ℝ):ℂ)=((s-1:ℝ):ℂ)*(rootEnergy Δ s:ℂ) by push_cast; rfl]
      dsimp only [P]
      linear_combination -((s-1:ℝ):ℂ)*F
    rw [id,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg]
    apply mul_nonneg (sub_nonneg.mpr s1.le)
    exact tsum_nonneg (fun _=>by unfold rootTerm; split_ifs <;> positivity)
  refine ⟨‖V‖,?_,lim.congr' approxRoot⟩
  have c0 : 0≤c := zero_le_one.trans cp
  dsimp only [V]
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg c0]
  have prod := mul_le_mul_of_nonneg_left cp (norm_nonneg (CharacterAbel.continued χ 1))
  rw [mul_one] at prod
  exact (div_le_div_of_nonneg_left (norm_nonneg _) zetaTwoNorm.1 zetaTwoNorm.2).trans
    (div_le_div_of_nonneg_right prod zetaTwoNorm.1.le)

end EllipticEpsteinEuler

#print axioms EllipticEpsteinEuler.rootProduct
#print axioms EllipticEpsteinEuler.factorIdentity
#print axioms EllipticEpsteinEuler.rightResidue
