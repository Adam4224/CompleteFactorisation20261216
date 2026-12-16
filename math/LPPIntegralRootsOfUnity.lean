module

public import LPPIntegralNormUnits
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

/-! Astra 6.2. The exact stabilizer weight in LPP II is the root-of-unity
weight in the actual, possibly nonmaximal integral order. -/
noncomputable section
namespace LPPIntegralRootsOfUnity
open Polynomial LPPWeilBox LPPWeilFieldModel LPPTraceDualLattice LPPIntegralTrace
open LPPQuarticRealSubfield LPPPolarizedInvolution LPPDeligneTraceForm
open LPPIntegralClass LPPIntegralNormUnits LPPIntegralDiscriminant
open scoped Polynomial ComplexConjugate
set_option maxHeartbeats 5000000
set_option maxRecDepth 11000
variable {p : ℕ} {a b : ℤ}

theorem norm_one_iff_root_of_unity (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (u : (Order p a b)ˣ) :
    normOne u ↔ ∃ n : ℕ,0<n ∧ u^n=1 := by
  let K := QuarticField p a b
  letI : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual large box r1⟩
  letI : Field K := AdjoinRoot.instField
  letI : NumberField K :=
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.of_basis
        (AdjoinRoot.powerBasis (LPPWeilRootPairing.monic p a b).ne_zero).basis }
  let e := quarticEquiv large box r1
  let g : Order p a b →+* K := e.symm.toRingEquiv.toRingHom.comp (includeInt (p:ℤ) a b)
  have gInj : Function.Injective g := e.symm.injective.comp (includeInjective (p:ℤ) a b)
  let x : K := g (u:Order p a b)
  have c : g (integralConj (p:ℤ) a b (u:Order p a b))=quarticConj large box r1 x := by
    change e.symm (includeInt (p:ℤ) a b (integralConj (p:ℤ) a b (u:Order p a b))) =
      e.symm (conjugation (p:ℤ) a b (e (e.symm (includeInt (p:ℤ) a b (u:Order p a b)))))
    rw [e.apply_symm_apply,conjugationInt]
  have scale : normOne u ↔ x*quarticConj large box r1 x=1 := by
    unfold normOne
    rw [←c,←map_mul,←map_one g]
    exact gInj.eq_iff.symm
  have unitPow (n : ℕ) : u^n=1 ↔ x^n=1 := by
    constructor
    · intro h
      have uv := congrArg (fun v : (Order p a b)ˣ => g (v:Order p a b)) h
      simpa only [Units.val_pow_eq_pow_val,Units.val_one,map_pow,map_one,x] using uv
    · intro h
      apply Units.ext
      apply gInj
      simpa only [Units.val_pow_eq_pow_val,Units.val_one,map_pow,map_one,x] using h
  rw [scale]
  constructor
  · intro norm
    letI : Module.Finite ℤ (Order p a b) := Module.Finite.of_basis (fullBasis (p:ℤ) a b)
    have noetherian : IsNoetherian ℤ (Order p a b) := inferInstance
    have integr : IsIntegral ℤ x := by
      let j : Order p a b →ₐ[ℤ] K :=
        { toRingHom := g
          commutes' := by intro n; simp [map_intCast] }
      exact IsIntegral.map (A:=ℤ) j (isIntegral_of_noetherian noetherian (u:Order p a b))
    have all (f : K→+*ℂ) : ‖f x‖=1 := by
      have h := congrArg f norm
      have cj : f (quarticConj large box r1 x)=conj (f x) := embedConj large box r1 f.toRatAlgHom x
      rw [map_mul,map_one,cj,Complex.mul_conj] at h
      have q := congrArg Complex.re h
      change Complex.normSq (f x)=1 at q
      rw [Complex.normSq_eq_norm_sq] at q
      nlinarith [norm_nonneg (f x)]
    obtain ⟨n,nn,hn⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ integr all
    exact ⟨n,nn,(unitPow n).mpr hn⟩
  · rintro ⟨n,nn,hn⟩
    have xPow := (unitPow n).mp hn
    obtain ⟨f⟩ := complexExists p a b
    have fPow : (f x)^n=1 := by rw [←map_pow,xPow,map_one]
    have nrm := Complex.norm_eq_one_of_pow_eq_one fPow nn.ne'
    apply f.injective
    change f (x*quarticConj large box r1 x)=f 1
    rw [map_mul f,map_one f]
    calc
      _ = f x * conj (f x) :=
        congrArg (fun w : ℂ => f x * w) (embedConj large box r1 f x)
      _ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, nrm, one_pow] <;> rfl

theorem stable_iff_root_of_unity (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I : Lattice p a b) (c : (CM p a b)ˣ) :
    Stabilizes I c ↔ ∃ u : (Order p a b)ˣ, liftUnit u=c ∧ ∃ n : ℕ,0<n ∧ u^n=1 := by
  rw [stable_iff_norm_one]
  simp only [norm_one_iff_root_of_unity large box r1]

#print axioms norm_one_iff_root_of_unity
#print axioms stable_iff_root_of_unity
end LPPIntegralRootsOfUnity
