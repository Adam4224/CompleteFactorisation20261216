module

public import AuxiliaryActualIncidence
public import AuxiliaryIncomingReferenceBudget

@[expose] public section

/-! Astra 6.2. Charge an arbitrary child event on the same original
auxiliary coefficient tape against the native positive second moment.
All potential parent candidates remain in the majorant. -/
noncomputable section
namespace AuxiliaryChildDebit
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryOriginalMoment
open OriginalMainCalibration PhysicalPointTest
open AuxiliarySquareExpansion (mass)
open AuxiliaryFiniteTransfer (finite)
open AuxiliaryPrintedNativeMoments (hits weight)
open AuxiliaryActualIncidence (carrier)
open AuxiliaryIncomingReferenceBudget
open MainParentChildIncidences (tapeForm)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 5600000
set_option maxRecDepth 13500

abbrev Mask (q : ℕ) := ℕ→ℕ→ZMod q→List (Option ℤ)→Prop
abbrev PointMask (q : ℕ) := ℕ→ℕ→ZMod q→List (Option ℤ)→(ℕ×ℕ)→Prop

def childMass {n q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Mask q) :=
  markedMean u M f (fun Q r s xs=>if bad Q r s xs then 1 else 0)

theorem zeroOnMarks {n q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :
    markedMean u M f (fun _ _ (_ : ZMod q) _=>0)=0 := by
  simpa only [zero_mul] using scaleOnMarks u M f 0 (fun _ _ (_ : ZMod q) _=>1)

theorem sumOnMarks {ι : Type*} {n q M : ℕ} [NeZero q] (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (J : Finset ι)
    (g : ι→ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    markedMean u M f (fun Q r s xs=>∑k∈J,g k Q r s xs)=∑k∈J,markedMean u M f (g k) := by
  induction J using Finset.induction_on with
  | empty => simpa only [sum_empty] using zeroOnMarks (q:=q) u f
  | @insert k J hk ih => simp only [sum_insert hk,addOnMarks,ih]

theorem massNonneg {n q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Mask q) : 0≤childMass (M:=M) u f bad := by
  rw [←zeroOnMarks (q:=q) (M:=M) u f]
  apply orderedOnMarks
  intro Q _ r _ s xs _
  change (0:ℝ)≤ if bad Q r s xs then 1 else 0
  split <;> norm_num

private theorem optimizeYoung {x μ E : ℝ} (μ0 : 0≤μ) (E0 : 0≤E)
    (each : ∀t : ℝ,0<t → x≤t*μ+E/(4*t)) : x≤sqrt E*sqrt μ := by
  by_contra! gt
  have root0 : 0≤sqrt E*sqrt μ := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have xp : 0<x := root0.trans_lt gt
  by_cases μp : 0<μ
  · let t := x/(2*μ)
    have tp : 0<t := div_pos xp (mul_pos (by norm_num) μp)
    have eq : t*μ+E/(4*t)=x/2+(μ*E)/(2*x) := by
      dsimp only [t]
      field_simp [μp.ne',xp.ne'] <;> ring
    have big := sq_lt_sq' (by linarith only [xp,root0] : -x<sqrt E*sqrt μ) gt
    rw [mul_pow,sq_sqrt E0,sq_sqrt μ0,mul_comm E μ] at big
    have small : μ*E/(2*x)<x/2 := (div_lt_iff₀ (mul_pos (by norm_num) xp)).mpr (by nlinarith only [big])
    have h := each t tp
    rw [eq] at h
    linarith only [h,small]
  · have μz : μ=0 := le_antisymm (not_lt.mp μp) μ0
    let t := (E+1)/x
    have tp : 0<t := div_pos (add_pos_of_nonneg_of_pos E0 zero_lt_one) xp
    have eq : x*(4*t)=4*(E+1) := by dsimp only [t];field_simp [xp.ne']
    have lt : E/(4*t)<x := (div_lt_iff₀ (mul_pos (by norm_num) tp)).mpr (by rw [eq];linarith only [E0])
    have h := each t tp
    rw [μz,mul_zero,zero_add] at h
    exact (not_lt_of_ge h) lt

theorem masked {n q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Mask q) (I Z : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) {t c : ℝ}
    (t0 : 0≤t) (c0 : 0≤c)
    (bounds : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s xs,marked Q r (f Q r) s xs → I Q r s xs≤c*Z Q r s xs)
    (energy : markedMean u M f (fun Q r s xs=>(Z Q r s xs)^2)≤(125*t)^2) :
    markedMean u M f (fun Q r s xs=>if bad Q r s xs then I Q r s xs else 0)≤
      (125*(c*t))*sqrt (childMass (M:=M) u f bad) := by
  let E := (125*(c*t))^2
  have sc : sqrt E=125*(c*t) := sqrt_sq (mul_nonneg (by norm_num) (mul_nonneg c0 t0))
  rw [←sc]
  apply optimizeYoung (massNonneg u f bad) (sq_nonneg _)
  intro k kp
  let h := fun Q r (s : ZMod q) xs=> if bad Q r s xs then (1:ℝ) else 0
  let d := c^2/(4*k)
  have d0 : 0≤d := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) kp.le)
  have cmp := orderedOnMarks u M f (fun Q r s xs=>if bad Q r s xs then I Q r s xs else 0)
    (fun Q r s xs=>k*h Q r s xs+d*(Z Q r s xs)^2) (by
      intro Q hQ r hr s xs m
      by_cases b : bad Q r s xs
      · simp only [h,if_pos b,mul_one]
        apply (bounds Q hQ r hr s xs m).trans
        have hh := sq_nonneg (c*Z Q r s xs-2*k)
        change _≤k+c^2/(4*k)*(Z Q r s xs)^2
        have eq : k+c^2/(4*k)*(Z Q r s xs)^2=(4*k^2+(c*Z Q r s xs)^2)/(4*k) := by
          field_simp [kp.ne'] <;> ring
        rw [eq]
        exact (le_div_iff₀ (show 0<4*k by positivity)).mpr (by nlinarith only [hh])
      · simp only [h,if_neg b,mul_zero,zero_add]
        exact mul_nonneg d0 (sq_nonneg _))
  rw [addOnMarks,scaleOnMarks,scaleOnMarks] at cmp
  apply cmp.trans
  exact (add_le_add_right (mul_le_mul_of_nonneg_left energy d0) _).trans_eq
    (by dsimp only [E,d,childMass,h];ring)

theorem markedEnergy (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    alphabet mainD a N≤q → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (o : Mode (parentExp R N) (exponent R N) 1 zero_lt_one),
    ∀(large : 64≤N.size),
    let M := height d N
    let f := base.form
    let u := AuxiliaryActualRootLaw.sampler N large
    let b := AuxiliaryLocalCount.envelope R N q p o.ask
    let T := AuxiliaryTwentyReferences.ref R N q p*b
    let Z := hits (q:=q) R N p f o.ask
    0≤T ∧ markedMean u M f (fun Q r s xs=>(Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2)≤(125*T)^2 := by
  filter_upwards [AuxiliaryPrintedNativeMoments.numerator rh grh row 1 zero_lt_one,
    AuxiliaryActualBudget.trueReference rh row,AuxiliaryFiniteTransfer.original row,requestCaps row,
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    IntegerInputScales.geometry,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1] with
      N num floor transfer caps qmin geo B1
  intro n q p inst deg pp tag pc qlo req rough B₂ mon irr bd base o large M f u b T Z
  have pr : q.Prime := Fact.out
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have cond : q=1 ∨ q.Prime ∧ alphabet mainD a N≤q := Or.inr ⟨pr,qlo⟩
  have qY := (caps q p pr.pos pp req).2.1
  have positive (Q : ℕ) (_hQ : Q∈fieldPrimes M) (r : ℕ) (_hr : r∈offsets M) (s : ZMod q)
      (hs : admissible q Q r s) : 0<mass (Q:=Q) (r:=r) N (f Q r) s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) qR)).trans_le
      (transfer n q Q r deg qY (Or.inr ⟨pr,qmin.trans_le qlo⟩) (f Q r) s
        (Or.inr hs) (fun _=>0) (by simp)).1
  have mp : 0<AuxiliaryTwentyReferences.ref R N q p := (exp_pos _).trans_le (floor q p pp cond req)
  have bp : 0≤b := (div_nonneg (exp_pos _).le mp.le).trans (AuxiliaryLocalCount.floor R N q p o.ask)
  refine ⟨mul_nonneg mp.le bp,?_⟩
  rw [←AuxiliaryPrintedNativeMoments.markedTape large f (fun Q r s x=>(Z Q r s x)^2) positive]
  apply (num n q p deg pp tag pc cond req rough B₂ mon irr bd base o).trans
  have d := rpow_le_one_of_one_le_of_nonpos geo.1 (show -7*B N≤0 by linarith only [B1])
  change (4*(D N)^(-7*B N)+15600)*T^2≤(125*T)^2
  nlinarith only [mul_le_mul_of_nonneg_right d (sq_nonneg T),sq_nonneg T]

end AuxiliaryChildDebit
#print axioms AuxiliaryChildDebit.masked
#print axioms AuxiliaryChildDebit.markedEnergy
