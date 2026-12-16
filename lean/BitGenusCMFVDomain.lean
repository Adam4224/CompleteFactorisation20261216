module

public import BitGenusCMStability
public import BitGenusCMSix

@[expose] public section

/-! Frobenius and Verschiebung preserve the Kummer domain. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open LPPIntegralFrobenius
variable (C : CMChoice R)

def Ψ := diagonal C (includeInt (p:ℤ) a b (conjugateRoot (p:ℤ) a b))

omit [Fact p.Prime] in
theorem Ψ_eq : Ψ C = diagonal C (bar p a b (rationalRoot p a b)) := by
  simp only [Ψ,bar,rationalRoot,conjugationInt,integralConjRoot]

omit [Fact p.Prime] in
theorem ΦΨ (w : V) : Φ C (Ψ C w) = (p:ℂ) • w := by
  rw [Φ,Ψ_eq,← diagonal_mul,mul_comm,norm_root]
  apply PiLp.ext
  intro i
  rw [component,map_natCast]
  rfl

omit [Fact p.Prime] in
theorem Φ_adj (x y : V) : inner ℂ (Φ C x) y = inner ℂ x (Ψ C y) := by
  rw [Φ,diagonal_adjoint,Ψ_eq]

omit [Fact p.Prime] in
theorem Ψ_adj (x y : V) : inner ℂ (Ψ C x) y = inner ℂ x (Φ C y) := by
  rw [← inner_conj_symm,← Φ_adj,inner_conj_symm]

def frobSim : (periods C J).Similitude p where
  A := Φ C
  B := Ψ C
  period m := ⟨_,diagonal_period C J (unitRoot (p:ℤ) a b) m⟩
  adjoint_period m := ⟨_,diagonal_period C J (conjugateRoot (p:ℤ) a b) m⟩
  adjoint := Φ_adj C
  scale := hermitian C

def verschSim : (periods C J).Similitude p where
  A := Ψ C
  B := Φ C
  period := (frobSim J C).adjoint_period
  adjoint_period := (frobSim J C).period
  adjoint := Ψ_adj C
  scale x y := by rw [Ψ_adj,ΦΨ,inner_smul_right]

def openLifts := (sectionData D J).domain (prime_two D)

theorem Φ_preserves {z : V} (hz : z ∈ openLifts D J) : Φ D.choice z ∈ openLifts D J :=
  (verschSim J D.choice).stable (sectionData D J) (prime_two D) hz

theorem Ψ_preserves {z : V} (hz : z ∈ openLifts D J) : Ψ D.choice z ∈ openLifts D J :=
  (frobSim J D.choice).stable (sectionData D J) (prime_two D) hz

def locus : AddSubgroup (A J) :=
  ((openLifts D J).map (surface D J).proj).comap (points D.choice J)

theorem locus_iff {x : A J} {z : V} (h : (surface D J).proj z = points D.choice J x) :
    x ∈ locus D J ↔ z ∈ openLifts D J := by
  refine ⟨?_,fun hz => ⟨z,hz,h⟩⟩
  rintro ⟨w,hw,hwx⟩
  have e := hwx.trans h.symm
  rw [← sub_eq_zero,← map_sub,(surface D J).proj_zero] at e
  obtain ⟨m,hm⟩ := e
  have a : (surface D J).ι m ∈ openLifts D J := by
    have v := (sectionData D J).good_double (prime_two D)
      (Similitude.half_good (sectionData D J) m)
    rwa [twice_half] at v
  have b := (openLifts D J).sub_mem hw a
  rwa [hm,sub_sub_cancel] at b

theorem locus_step {x : A J} (hx : x ∈ locus D J) : F J x ∈ locus D J := by
  obtain ⟨z,hz,e⟩ := hx
  exact ⟨Φ D.choice z,Φ_preserves D J hz,by rw [points_F,← e,φ_proj]⟩

theorem locus_stable (x : A J) : F J x ∈ locus D J ↔ x ∈ locus D J := by
  refine ⟨fun h => ?_,locus_step D J⟩
  obtain ⟨_|n,hn,he⟩ := x.property
  · omega
  have iter (m : ℕ) : (F J)^[m] (F J x) ∈ locus D J := by
    induction m with
    | zero => exact h
    | succ m ih => rw [Function.iterate_succ_apply']; exact locus_step D J ih
  have e : (F J)^[n+1] x = x := Subtype.ext ((iterate_val J _ x).trans he)
  rw [Function.iterate_succ_apply] at e
  exact e ▸ iter n

theorem outside (x : A J) (h : x ∉ locus D J) : x ∈ support D J := by
  by_contra hx
  let z := (surface D J).lift (points D.choice J x)
  have e : (surface D J).proj z = points D.choice J x := proj_lift _ _
  exact h ((locus_iff D J e).mpr ((sectionData D J).good_of_value
    (rational_points D J e) (mt (support_iff D J e).mpr hx)))

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.locus_stable
