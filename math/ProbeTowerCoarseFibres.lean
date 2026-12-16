module

public import ProbeTowerCoarseConductor
public import Batteries.Tactic.OpenPrivate
public import LPPGeometryTransfer
import all LPPPicardQuintics

@[expose] public section

/-! Astra 6.2. The weaker asymptotic genus-two fibre multiplicity from
the elementary conductor fraction. -/

set_option linter.hashCommand false
set_option maxHeartbeats 11500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 250

noncomputable section
namespace ProbeTowerCoarseFibres
open Finset Real Polynomial NumberField
open LPPActualConductorSharp LPPActualClassNumber LPPActualIndexData
open LPPWeilBox LPPWeilSupply LPPPrintedFibres LPPPicardQuintics CantorRawQuinticFibre
open LPPActualPicard LPPCMMajorOrder
open scoped Polynomial BigOperators Classical
open private endpointPower from LPPPicardQuintics

def multiplicity (p : ℕ) : ℝ :=
  Real.exp (9*Real.log (p:ℝ)/2)/(100000*(Real.log (p:ℝ))^4)

def Fibres (size : ℕ → ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero p] [Fact p.Prime] [Fact (1<p)], 8100<p →
    ∃ (curves : Finset (ZMod p)[X]) (exceptions : Finset ℕ), exceptions.card≤p ∧
      (∀ f∈curves,f.natDegree=5 ∧ Squarefree f) ∧
      ∀ t : ℕ,(p:ℝ)^2-(p:ℝ)*Real.sqrt p/2≤(t:ℝ) →
        (t:ℝ)≤(p:ℝ)^2+(p:ℝ)*Real.sqrt p/2 → t∉exceptions →
          size p≤((curves.filter (fun f=>GuardedCantorPopulation.orderOf f=t)).card:ℝ)

theorem classNumber (stark : StarkInput) (finite : FiniteRingInput) (picard : PicardFormulaInput)
    {p : ℕ} {a b : ℤ} (R : Regular p a b) (reg : ¬∃ d : ℤ,d^2=deltaTwo p a b) :
    LPPPrintedFibres.discriminantScale p a b/(300000*(Real.log (p:ℝ))^4) ≤ mass R := by
  let D := actual R
  let s := Real.log (p:ℝ)
  let L := Real.log (D.deltaReal:ℝ)
  let M := Real.log (D.deltaK:ℝ)
  have q : (8100:ℝ)≤p := by exact_mod_cast R.large
  have p0 : 0<(p:ℝ) := by linarith
  have sp : 0<s := Real.log_pos (by linarith)
  have lp : 0<L := Real.log_pos (by exact_mod_cast D.deltaReal_gt_one)
  have mp : 0<M := Real.log_pos (by exact_mod_cast D.deltaK_gt_one)
  have logs := D.log_bounds
  have log16 : 3*Real.log (16:ℝ)≤s := by
    have h := Real.log_le_log (by norm_num : 0<(16:ℝ)^3)
      ((by norm_num : (16:ℝ)^3≤8100).trans q)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have log4 : 6*Real.log (4:ℝ)≤s := by
    have h := Real.log_le_log (by norm_num : 0<(4:ℝ)^6)
      ((by norm_num : (4:ℝ)^6≤8100).trans q)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have lcap : L≤(4/3)*s := by
    change L≤(4/3)*s
    have h : L≤Real.log (16*(p:ℝ)) := logs.2
    rw [Real.log_mul (by norm_num) p0.ne'] at h
    linarith only [h, log16]
  have mcap : M≤(14/3)*s := by
    have h : M≤4*Real.log (4*(p:ℝ)) := logs.1
    rw [Real.log_mul (by norm_num) p0.ne'] at h
    linarith only [h, log4]
  have ir : 0≤ indexRatio R := by
    unfold indexRatio
    positivity
  have sr : 0≤sqrtRatio R := by unfold sqrtRatio; positivity
  have an := stark p a b R reg
  change sqrtRatio R/((21.243*4.270*5:ℝ)*(L*M)) ≤ actualRatio R at an
  have frac := ProbeTowerCoarseConductor.actual_fraction_by_log finite R
  change 1/(25*s^2) ≤ actualFraction R at frac
  have ar : 0≤actualRatio R := (div_nonneg sr (by positivity)).trans an
  have t := mul_le_mul an (mul_le_mul_of_nonneg_left frac ir) (show 0≤ indexRatio R*(1/(25*s^2)) by positivity) ar
  have comp := (div_le_div_of_nonneg_right t (by norm_num : (0:ℝ)≤4)).trans (picard p a b R)
  have eq : ((sqrtRatio R/((21.243*4.270*5:ℝ)*(L*M)))*(indexRatio R*(1/(25*s^2))))/4 =
      LPPPrintedFibres.discriminantScale p a b/((4*21.243*4.270*5*25:ℝ)*s^2*L*M) := by
    rw [←sqrtIdentity R]
    field_simp [lp.ne',mp.ne',sp.ne']
  rw [eq] at comp
  have den : (4*21.243*4.270*5*25:ℝ)*s^2*L*M ≤ 300000*s^4 := calc
    _ ≤ (4*21.243*4.270*5*25:ℝ)*s^2*((4/3)*s)*((14/3)*s) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left lcap (by positivity)) mcap mp.le (by positivity)
    _ = ((4*21.243*4.270*5*25:ℝ)*(4/3)*(14/3))*s^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact (div_le_div_of_nonneg_left (by unfold LPPPrintedFibres.discriminantScale; positivity)
    (by positivity) den).trans comp

private theorem coarseRaw {p : ℕ} [Fact p.Prime] [NeZero p] [Fact (1<p)] {a b : ℤ}
    {R : Regular p a b} {t : ℕ} (G : GeometricRealization R t) (two : (2:ZMod p)≠0)
    (density : 4*(p:ℝ)*Real.sqrt p/(300000*(Real.log (p:ℝ))^4) ≤ mass R) :
    multiplicity p ≤ ((orderFibre p t).card:ℝ) := by
  let q := (p:ℝ)
  let s := Real.log q
  have large : (8100:ℝ)≤q := by
    change (8100:ℝ)≤(p:ℝ)
    exact_mod_cast R.large
  have q0 : 0<q := by linarith
  have s0 : 0<s := Real.log_pos (by linarith)
  have fac : 3*q^2≤4*(q-1)^2 := by
    have comp : (9/10:ℝ)*q≤q-1 := by linarith
    have square := pow_le_pow_left₀ (by positivity : 0≤(9/10:ℝ)*q) comp 2
    nlinarith only [square,sq_nonneg q]
  have scaled := mul_le_mul_of_nonneg_right fac (show 0≤q^2*Real.sqrt q*s^4 by positivity)
  have price : multiplicity p ≤ q*(q-1)^2*(4*q*Real.sqrt q/(300000*s^4)) := by
    change Real.exp (9*Real.log (p:ℝ)/2)/(100000*s^4) ≤ _
    rw [endpointPower q0, ←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    change q^4*Real.sqrt q*(300000*s^4) ≤ q*(q-1)^2*(4*q*Real.sqrt q)*(100000*s^4)
    nlinarith only [scaled]
  exact price.trans ((mul_le_mul_of_nonneg_left density (by positivity)).trans (rawMultiplicity G two))

theorem fibres (stark : StarkInput) (finite : FiniteRingInput) (picard : PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) : Fibres multiplicity := by
  intro p _ _ _ large
  let prime : p.Prime := Fact.out
  have big : 8100≤p := large.le
  refine ⟨allModels p,naturalExceptions p,
    (LPPWeilSupply.proposition24b prime big).1,fun f hf=>memAllModels.mp hf,?_⟩
  intro z lo hi good
  have li : (p:ℝ)^2-(p:ℝ)*Real.sqrt p/2≤((z:ℤ):ℝ) := by exact_mod_cast lo
  have ui : ((z:ℤ):ℝ)≤(p:ℝ)^2+(p:ℝ)*Real.sqrt p/2 := by exact_mod_cast hi
  have ez : (z:ℤ)∉exceptions p := fun hz=>good
    (Finset.mem_image.mpr ⟨(z:ℤ),hz,Int.toNat_natCast z⟩)
  obtain ⟨a,b,box,odd,ordinary,reg1,reg2,order,_,_⟩ := central prime big li ui ez
  let R : Regular p a b := ⟨big,box,reg1⟩
  obtain ⟨G⟩ := LPPGeometryTransfer.geometricInput geometry p a b R odd ordinary reg2 z order
  have lower := LPPWeilSupply.discriminantScale big box
  exact coarseRaw G (LPPGeometryTransfer.two_ne big)
    ((div_le_div_of_nonneg_right lower (by positivity)).trans (classNumber stark finite picard R reg2))

end ProbeTowerCoarseFibres

#print axioms ProbeTowerCoarseFibres.fibres
