module

public import NativeLateMainRootTape
public import NativeLateMainWeightedTail
public import LateAuxiliaryMarkNormalization
public import Batteries.Tactic.OpenPrivate
import all LateAuxiliaryMarkNormalization

@[expose] public section

/-! Astra 6.2. The weighted complete late-main rational tail and energy on
the same literal bounded, rooted coefficient law. -/
noncomputable section
namespace NativeLateMainMark

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthIncomingNormalization (M y)
open FifthIncomingPublic (markedMean)
open OriginalSignedRootTape (finiteMass)
open NativeWeightedRoutedTail (denominator center discrepancy)
open NativeWeightedRoutedTailBound (event)
open FifthOwnRationalPopulation (mesh)
open scoped Classical BigOperators Topology
open private averageOneLower from LateAuxiliaryMarkNormalization
set_option maxRecDepth 17000
set_option maxHeartbeats 6100000

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

private theorem admissibleMean {q M : ℕ} [Fact q.Prime] (qM : q≤3*M/4)
    (env : 0<envSize M) : (1:ℝ)/2≤FifthChildRationalGrid.markedMean q M (fun _ _ _=>1) := by
  have eq (Q : ℕ) : AuxiliaryTaggedEnergy.labels q M Q=allowedLabels q M Q := by
    unfold AuxiliaryTaggedEnergy.labels allowedLabels
    apply Finset.filter_congr
    intro t _
    simp only [isUnit_iff_ne_zero,sub_ne_zero,admissible]
  have l := averageOneLower (Or.inr (Fact.out : q.Prime)) qM env
  unfold AuxiliaryOriginalMoment.avg at l
  simp_rw [eq] at l
  rwa [FifthChildRationalGrid.markedMeanSum]

def weight {d q : ℕ} (k N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (d+2))
    (Q r : ℕ) (s : ZMod q) : ℝ :=
  (q:ℝ)*finiteMass N.size (sigma k N) (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s)

theorem projection {k N n q M : ℕ} [Fact q.Prime] (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (g : ℕ→ℕ→ZMod q→ℝ) :
    markedMean (originalSampler k N large) M f (fun Q r s _=>g Q r s)=
      FifthChildRationalGrid.markedMean q M (fun Q r s=>weight k N f Q r s*g Q r s) := by
  let W := fun Q r (s : ZMod q)=>weight k N f Q r s
  change markedMean (originalSampler k N large) M f
    (fun Q r s xs=>(fun _ : Fin (n+2)→ℤ=>g Q r s) (PhysicalFiniteSampler.decode (n+2) xs))=_
  rw [publicTape large f (fun Q r s _=>g Q r s)]
  have pt (Q r : ℕ) (s : ZMod q) : (if admissible q Q r s then
        DyadicCoefficientDraw.tape (sigma k N) N.size (n+2)
          (DyadicSearchLaw.completed
            ((FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s).indicator (fun _=>g Q r s))) else 0)=
      (if admissible q Q r s then (W Q r s*g Q r s)/(q:ℝ) else 0) := by
    by_cases ad : admissible q Q r s
    · rw [if_pos ad,if_pos ad]
      let R := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
      have eq : DyadicSearchLaw.completed (R.indicator (fun _=>g Q r s))=
          fun xs => g Q r s*DyadicSearchLaw.completed (R.indicator (fun _=>(1:ℝ))) xs := by
        funext xs
        simp only [DyadicSearchLaw.completed]
        split
        · by_cases h : PhysicalFiniteSampler.decode (n+2) xs∈R <;> simp [h,Set.indicator]
        · simp
      change DyadicCoefficientDraw.tape (sigma k N) N.size (n+2)
        (DyadicSearchLaw.completed (R.indicator (fun _=>g Q r s)))=_
      rw [eq,←originalSamplerTape k N large,vectorScale]
      change g Q r s*finiteMass N.size (sigma k N) R=_
      have qp : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
      dsimp only [W,weight]
      field_simp [qp]
      ring
    · rw [if_neg ad,if_neg ad]
  simp_rw [pt]
  unfold FifthChildRationalGrid.markedMean originalMean
  have eq (Q r : ℕ) (s : ZMod q) :
      (if admissible q Q r s then (W Q r s*g Q r s)/(q:ℝ) else 0)=
        (if admissible q Q r s then W Q r s*g Q r s else 0)/(q:ℝ) := by split <;> simp
  simp_rw [eq,←sum_div]
  ring

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀n,n+2=mainDegree N → ∀q : Incoming k N,
      ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let u := originalSampler k N large
      let mass := markedMean u (M N) f (fun _ _ (_ : ZMod q.val) _=>1)
      (1:ℝ)/8≤mass ∧ mass≤3 ∧ ∀g : ℕ→ℕ→ZMod q.val→ℝ,
        (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s,admissible q.val Q r s → 0≤g Q r s) →
        markedMean u (M N) f (fun Q r s _=>g Q r s)≤3*FifthChildRationalGrid.markedMean q.val (M N) g := by
  filter_upwards [finite late,legalRoot late,originalEnv rh] with N tape root env
  intro n deg q large f u mass
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let W := weight (q:=q.val) k N f
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr (incomingData q).1.pos
  have data (Q r : ℕ) (s : ZMod q.val) (ad : admissible q.val Q r s) :
      (1:ℝ)/4≤W Q r s ∧ W Q r s≤3 := by
    have law := tape n deg q large Q r (f Q r) s ad (fun _=>0) (by simp)
    refine ⟨?_,law.2.1⟩
    have h := mul_le_mul_of_nonneg_left law.1 q0.le
    have eq : (q.val:ℝ)*(1/(4*(q.val:ℝ)))=1/4 := by field_simp [q0.ne']
    rw [eq] at h
    exact h
  have id : mass=FifthChildRationalGrid.markedMean q.val (M N) W := by
    simpa only [mass,u,mul_one,W] using (projection (q:=q.val) large f (fun _ _ _=>1))
  refine ⟨?_,?_,?_⟩
  · rw [id]
    have l := FifthChildRationalGrid.markedMono q.val (M N) (fun _ _ _=>(1:ℝ)/4) W
      (fun Q _ r _ s hs=>(data Q r s hs).1)
    have c : (fun (_ _ : ℕ) (_ : ZMod q.val)=>(1:ℝ)/4)=(fun _ _ _=>((1:ℝ)/4)*1) := by funext _ _ _;ring
    rw [c,FifthChildRationalGrid.markedScale] at l
    have h := admissibleMean (root q).2.2.1 env
    linarith only [l,h]
  · rw [id]
    exact (FifthChildRationalGrid.markedMono q.val (M N) W (fun _ _ _=>3)
      (fun Q _ r _ s hs=>(data Q r s hs).2)).trans
      (FifthChildRationalGrid.markedConst q.val (M N) env (by norm_num))
  · intro g g0
    rw [show u=originalSampler k N large from rfl,projection]
    have h := FifthChildRationalGrid.markedMono q.val (M N) (fun Q r s=>W Q r s*g Q r s)
      (fun Q r s=>3*g Q r s)
      (fun Q hQ r hr s hs=>mul_le_mul_of_nonneg_right (data Q r s hs).2 (g0 Q hQ r hr s hs))
    rwa [FifthChildRationalGrid.markedScale] at h

theorem weighted {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ωp : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀ (n : ℕ),n+2=mainDegree N → ∀ (large : 64≤N.size)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let u := originalSampler k N large
      let mass := markedMean u (M N) f (fun _ _ (_ : ZMod q.val) _=>1)
      let V := sourceWidth k N i
      let P := lowEdge s
      let m := sourceReference q.val (y N) (M N) V P
      (1:ℝ)/8≤mass ∧ mass≤3 ∧
      ∀w : ℕ→ℝ,(∀b∈denominator V,ω≤w b ∧ |w b|≤1) →
        markedMean u (M N) f (fun Q r t _=>event q.val (y N) (M N) V P w Q r t)/mass≤
          24*(D N)^(-7*B N) ∧
        markedMean u (M N) f (fun Q r t _=>(discrepancy q.val (y N) (M N) V P w Q r t)^2)/mass≤
          96*m^2/(mesh N:ℝ)^2 := by
  filter_upwards [original late rh,NativeLateMainWeightedRational.energy late rh grh,
    NativeLateMainWeightedTail.original late rh grh ω ωp,geometry] with N mark e t geo
  intro i s hs q hq n d large f u mass V P m
  obtain ⟨ml,mu,project⟩ := mark n d q large f
  have mp : 0<mass := (by norm_num : (0:ℝ)<1/8).trans_le ml
  refine ⟨ml,mu,?_⟩
  intro w wb
  constructor
  · apply (div_le_iff₀ mp).mpr
    have a := project (event q.val (y N) (M N) V P w)
      (fun _ _ _ _ _ _=>by unfold event;split <;> norm_num)
    have b := mul_le_mul_of_nonneg_left (t i s hs q hq w wb) (by norm_num : (0:ℝ)≤3)
    have c0 : 0≤24*(D N)^(-7*B N) := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)
    have c := mul_le_mul_of_nonneg_left (show (1:ℝ)/8≤mass from ml) c0
    exact a.trans (b.trans (by linarith only [c,show 24*(D N)^(-7*B N)*(1/8)=3*(D N)^(-7*B N) by ring]))
  · apply (div_le_iff₀ mp).mpr
    have a := project (fun Q r s=>(discrepancy q.val (y N) (M N) V P w Q r s)^2)
      (fun _ _ _ _ _ _=>sq_nonneg _)
    have b := mul_le_mul_of_nonneg_left (e i s hs q hq w (fun b hb=>(wb b hb).2)) (by norm_num : (0:ℝ)≤3)
    have c := mul_le_mul_of_nonneg_left (show (1:ℝ)/8≤mass from ml) (show 0≤96*m^2/(mesh N:ℝ)^2 by positivity)
    have id : 3*(4*m^2/(mesh N:ℝ)^2)=96*m^2/(mesh N:ℝ)^2*(1/8) := by ring
    exact a.trans (b.trans (id.le.trans c))

end NativeLateMainMark
