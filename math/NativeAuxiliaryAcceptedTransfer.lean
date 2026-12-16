module

public import NativeAuxiliaryAcceptedMeasure

@[expose] public section

/-! Astra 6.2. The accepted coefficient mean and both normalized
second moments, expressed on the finite rational/root mixture. -/
noncomputable section
namespace NativeAuxiliaryAcceptedTransfer

open Finset Real FiniteExpectation OriginalFieldLaw FifthIncoming
open AuxiliaryTaggedEnergy AuxiliaryOriginalMoment NativeAuxiliaryAcceptedMeasure
open scoped BigOperators Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

structure Experiment (Ω : Type*) (q M : ℕ) [NeZero q] where
  w : ℕ→(ℕ×ZMod q)→ℝ
  nonneg : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤w Q t
  env : 0<envSize M
  wm : 0<avg q M w
  localLaw : Address q→Law Ω
  A : Address q→Ω→Prop
  Z : Address q→Ω→ℝ

variable {Ω : Type*} {q M : ℕ} [NeZero q] (E : Experiment Ω q M)

def original : Law (Joint (q:=q) Ω) :=
  joint (rationals q M E.w E.nonneg E.env E.wm) E.localLaw

def guard (x : Joint (q:=q) Ω) : Prop := E.A x.1 x.2
def count (x : Joint (q:=q) Ω) : ℝ := E.Z x.1 x.2

def μ : ℝ := (original E).mean (count E)
def square : ℝ := (original E).mean (fun x=>(count E x)^2)
def loss : ℝ := (original E).prob (fun x=>¬guard E x)
def fraction : ℝ := (original E).prob (guard E)

def law : Law (Joint (q:=q) Ω) := conditioned (original E) (guard E)
def acceptedMean : ℝ := (law E).mean (count E)
def acceptedSquare : ℝ := (law E).mean (fun x=>(count E x)^2)

def onFibre (z : Address q) : Law Ω := conditioned (E.localLaw z) (E.A z)
def fibreRatio (z : Address q) : ℝ :=
  (E.localLaw z).mean (fun x=>(E.Z z x)^2)/((E.localLaw z).mean (E.Z z))^2
def acceptedFibreRatio (z : Address q) : ℝ :=
  (onFibre E z).mean (fun x=>(E.Z z x)^2)/((onFibre E z).mean (E.Z z))^2
def originalFibres : ℝ := avg q M (fun Q t=>E.w Q t*fibreRatio E ⟨Q,t⟩)/avg q M E.w
def acceptedFibres : ℝ :=
  (avg q M (fun Q t=>E.w Q t*(E.localLaw ⟨Q,t⟩).prob (E.A ⟨Q,t⟩)*acceptedFibreRatio E ⟨Q,t⟩)
    /avg q M E.w)/fraction E

theorem meanFormula (F : Joint (q:=q) Ω→ℝ) :
    (original E).mean F=
      avg q M (fun Q t=>E.w Q t*(E.localLaw ⟨Q,t⟩).mean (fun x=>F ⟨⟨Q,t⟩,x⟩))/avg q M E.w :=
  NativeAuxiliaryAcceptedMeasure.jointMean E.w E.nonneg E.env E.wm E.localLaw F

theorem transfer {C L : ℝ} (cp : 0<C)
    (mp : 0<μ E) (sec : square E/(μ E)^2≤C)
    (small : loss E≤1/(4*C)) (room : loss E≤1/2)
    (z0 : ∀ z x,0≤E.Z z x) (L0 : 0≤L) (fibres : originalFibres E≤L)
    (localBound : ∀ Q∈fieldPrimes M,∀ t∈labels q M Q,
      let z : Address q := ⟨Q,t⟩
      (E.localLaw z).prob (E.A z)*acceptedFibreRatio E z≤(81/64:ℝ)*fibreRatio E z) :
    (1:ℝ)/2≤fraction E ∧ μ E/2≤acceptedMean E ∧ acceptedMean E≤2*μ E ∧
    0<acceptedMean E ∧ acceptedSquare E/(acceptedMean E)^2≤4*C ∧
    acceptedFibres E≤(81/32:ℝ)*L := by
  have full := AcceptedCountTransfer.complement (original E) (guard E)
  change fraction E+loss E=1 at full
  have ah : (1:ℝ)/2≤fraction E := by linarith only [full,room]
  have ap := (by norm_num : (0:ℝ)<1/2).trans_le ah
  have a1 : fraction E≤1 := by
    have l0 : 0≤loss E := (original E).mean_nonneg (fun x _=>by
      by_cases hx : guard E x <;> simp [hx])
    linarith only [full,l0]
  obtain ⟨_,low,p,rs⟩ := NativeAuxiliaryAcceptedMeasure.relative (original E) (guard E) (count E) cp mp sec small
  change μ E/2≤fraction E*acceptedMean E at low
  change 0<acceptedMean E at p
  change acceptedSquare E/(acceptedMean E)^2≤4*C at rs
  have lower := low.trans (mul_le_of_le_one_left p.le a1)
  have upper : acceptedMean E≤2*μ E := by
    have h : fraction E*acceptedMean E≤μ E := by
      change (original E).prob (guard E)*(conditioned (original E) (guard E)).mean (count E)≤_
      rw [conditionalIntegral]
      apply (original E).mono
      intro x _
      by_cases a : guard E x
      · rw [keep,if_pos a]
      · rw [keep,if_neg a];exact z0 _ _
    linarith only [h,mul_le_mul_of_nonneg_right ah p.le]
  have raw := avgMono (q:=q) (M:=M)
    (f:=fun Q t=>E.w Q t*(E.localLaw ⟨Q,t⟩).prob (E.A ⟨Q,t⟩)*acceptedFibreRatio E ⟨Q,t⟩)
    (g:=fun Q t=>(81/64:ℝ)*(E.w Q t*fibreRatio E ⟨Q,t⟩)) (fun Q hQ t ht=>by
      have v := mul_le_mul_of_nonneg_left (localBound Q hQ t ht) (E.nonneg Q hQ t ht)
      exact (by linarith only [v] : E.w Q t*((E.localLaw ⟨Q,t⟩).prob (E.A ⟨Q,t⟩)*acceptedFibreRatio E ⟨Q,t⟩)≤
        (81/64:ℝ)*(E.w Q t*fibreRatio E ⟨Q,t⟩)).trans_eq' (by ring))
  rw [avgScale] at raw
  have f0 := mul_le_mul_of_nonneg_left fibres (by norm_num : (0:ℝ)≤81/64)
  unfold originalFibres at f0
  rw [←mul_div_assoc] at f0
  have bound := (div_le_div_of_nonneg_right raw E.wm.le).trans f0
  have fcap : acceptedFibres E≤(81/32:ℝ)*L := by
    apply (div_le_iff₀ ap).mpr
    exact bound.trans (by nlinarith only [mul_le_mul_of_nonneg_left ah L0])
  exact ⟨ah,lower,upper,p,rs,fcap⟩

end NativeAuxiliaryAcceptedTransfer
