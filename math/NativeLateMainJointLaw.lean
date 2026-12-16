module

public import NativeLateMainAccepted
public import PhysicalRootedLaw
public import PhysicalPrimeSetupTransfer

@[expose] public section

/-! Astra 6.2. The actual rounded late-main field and a marked root
as one finite probability law, with the same field/setup test as the
raw coefficient experiment. -/
noncomputable section
namespace NativeLateMainJointLaw

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming 
open NativeLateMainSchedule (sigma)
open NativeLateMainIncoming NativeLateMainRootTape
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily markedMean)
open FiniteExpectation OriginalFieldLaw OriginalFiniteCoefficientLaw PhysicalAcceptedMoments
open MainPrivateGenusLimit (Rough)
open scoped Classical BigOperators Topology
set_option maxRecDepth 20000
set_option maxHeartbeats 6900000

abbrev Tape := PhysicalRootedLaw.Tape

def law (k N M d : ℕ) (large : 64≤N.size) (env : 0<envSize M) : Law Tape :=
  joint (PhysicalUnmarkedLaw.rational M env)
    (fun _=>vectors (sigma k N) N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) d)

def lift {S : Type*} (F : ℕ→ℕ→S→List (Option ℤ)→ℝ) (z : Tape×S) : ℝ :=
  F z.1.1.1 z.1.1.2 z.2 z.1.2

theorem original {k N M d q : ℕ} [NeZero q] (large : 64≤N.size) (env : 0<envSize M)
    (f : ℕ→ℕ→FieldIncidences.Form d) (F : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    PhysicalRootedLaw.count (law k N M d large env) (PhysicalRootedLaw.mark f) (lift F)=
      markedMean (originalSampler k N large) M f F := by
  let P := vectors (sigma k N) N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) d
  let g := fun Q r xs=>∑t : ZMod q,if FifthIncomingPublic.marked Q r (f Q r) t xs then F Q r t xs else 0
  have h := PhysicalUnmarkedLaw.integrate P M env g
  have e (Q r : ℕ) : P.mean (g Q r)=SamplerTransfer.vector
      (originalSampler k N large).mean d (g Q r) := by
    rw [originalSamplerTape]
    exact OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
  simp_rw [e] at h
  exact h

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def accepted {N n : ℕ} [NeZero N] (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : Tape) : Prop :=
  accept (N:=N) z.1.1 z.1.2 (f z.1.1 z.1.2) z.2

theorem massBounds {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
      ∀ (n : ℕ),n+2=mainDegree N → ∀q : Incoming k N,
      ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂)
        (large : 64≤N.size) (env : 0<envSize (M N)),
      let P := law k N (M N) (n+2) large env
      let f := base.form
      let R := PhysicalRootedLaw.mark (q:=q.val) f
      let A := accepted (N:=N) f
      let mass := PhysicalRootedLaw.count P R (fun _=>1)
      let save := PhysicalRootedLaw.count P R (fun z=>if A z.1 then 1 else 0)
      1/8≤mass ∧ 1/16≤save ∧ ∀mp : 0<mass,
        let J := PhysicalRootedLaw.rooted P R mp
        1/2≤J.prob (fun z=>A z.1) ∧
        1-J.prob (fun z=>A z.1)≤48*exp (-H N) := by
  filter_upwards [NativeLateMainAccepted.original late rh 1 zero_lt_one,NativeLateMainAccepted.restrict late rh,
    NativeLateMainMark.original late rh] with N debit keep measure
  intro nz odd rough n deg q B₂ base large env P f R A mm save
  let u := originalSampler k N large
  let ν := markedMean u (M N) f (q:=q.val)
  let mask := fun Q r=>accept (N:=N) Q r (f Q r)
  have mEq : mm=ν (fun _ _ _ _=>1) := original (k:=k) (q:=q.val) large env f (fun _ _ _ _=>1)
  have sEq : save=ν (fun Q r _ xs=>if mask Q r xs then 1 else 0) := original (k:=k) (q:=q.val) large env f (fun Q r _ xs=>if mask Q r xs then 1 else 0)
  have raw := (measure n deg q large f).1
  have mLow : (1:ℝ)/8≤mm := mEq ▸ raw
  obtain ⟨sl,sh,_⟩ := keep odd rough n q deg base large
  have saveLow : 1/16≤save := sEq ▸ sl
  have half : mm/2≤save := by rw [mEq,sEq];exact sh
  have lost := debit odd rough n q deg base large
  simp only [one_mul] at lost
  have dec := PhysicalInternalGuardMass.split (q:=q.val) u (M N) f mask
  have d : mm-save≤6*exp (-H N) := by
    rw [mEq,sEq]
    change ν (fun Q r _ xs=>if mask Q r xs then 1 else 0)+
      ν (fun Q r _ xs=>if mask Q r xs then 0 else 1)=ν (fun _ _ _ _=>1) at dec
    linarith only [dec,lost]
  refine ⟨mLow,saveLow,?_⟩
  intro mp J
  have e : J.prob (fun z=>A z.1)=save/mm := PhysicalRootedLaw.mean P R mp _
  rw [e]
  refine ⟨(le_div_iff₀ mp).mpr (by linarith only [half]),?_⟩
  rw [show 1-save/mm=(mm-save)/mm by field_simp [mp.ne']]
  apply (div_le_iff₀ mp).mpr
  have h := mul_le_mul_of_nonneg_left mLow (exp_pos (-H N)).le
  linarith only [d,h]

theorem normalized {k N M n q : ℕ} [NeZero N] [NeZero q]
    (large : 64≤N.size) (env : 0<envSize M)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (F : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    let P := law k N M (n+2) large env
    let R := PhysicalRootedLaw.mark (q:=q) f
    let A := accepted (N:=N) f
    let mm := PhysicalRootedLaw.count P R (fun _=>1)
    let ss := PhysicalRootedLaw.count P R (fun z=>if A z.1 then 1 else 0)
    let ν := markedMean (originalSampler k N large) M f (q:=q)
    ∀ mp : 0<mm,∀ _sp : 0<ss,
      (PhysicalRootedLaw.rooted P R mp).mean (lift F)=ν F/ν (fun _ _ _ _=>1) ∧
      (conditioned (PhysicalRootedLaw.rooted P R mp) (fun z=>A z.1)).mean (lift F)=
        ν (fun Q r t xs=>if accept (N:=N) Q r (f Q r) xs then F Q r t xs else 0)/
          ν (fun Q r _ xs=>if accept (N:=N) Q r (f Q r) xs then 1 else 0) := by
  intro P R A mm ss ν mp sp
  have mEq : mm=ν (fun _ _ _ _=>1) := original (k:=k) (q:=q) large env f (fun _ _ _ _=>1)
  have sEq : ss=ν (fun Q r _ xs=>if accept (N:=N) Q r (f Q r) xs then 1 else 0) := original (k:=k) (q:=q) large env f (fun Q r _ xs=>if accept (N:=N) Q r (f Q r) xs then 1 else 0)
  constructor
  · rw [PhysicalRootedLaw.mean]
    exact congrArg₂ (fun x y=>x/y) (original (k:=k) large env f F) mEq
  · rw [PhysicalRootedLaw.accepted P R mp A sp]
    exact congrArg₂ (fun x y=>x/y) (original (k:=k) large env f (fun Q r t xs=>if accept (N:=N) Q r (f Q r) xs then F Q r t xs else 0)) sEq

end NativeLateMainJointLaw
