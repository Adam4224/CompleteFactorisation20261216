module

public import LateMainSourceCalibration
public import LateMainSourceSelection
public import LateMainSourceIncidence

@[expose] public section

/-! Astra 6.2. The first-step source load on the actual marked late
coefficient word is debited against its exact same-field child event. -/
noncomputable section
namespace LateMainSourceDebit
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards)
open NativeLateMainIncoming (Incoming incomingData)
open NativeLateMainJointLaw (law lift Tape)
open FifthIncomingPublic (BaseFamily markedMean sourceWeight sourceLoad sourceWeightCap)
open NativeLateMainRootTape (originalSampler)
open NativeLateMainProjection (points scale)
open NativeLateMainFixedCount (centre)
open PhysicalLateMainObservation (observed potential)
open LateMainSourceIncidence (load incomingDebit)
open LateMainSourceCalibration (parentWeight ceilingWeight)
open MainPrivateGenusLimit (Rough)
open FiniteExpectation OriginalFieldLaw
open scoped Topology Classical BigOperators
set_option maxHeartbeats 10500000
set_option maxRecDepth 19000

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem loadCap {k N n q : ℕ} [NeZero q] (i : Fin 5) (s : ℕ)
    (yp : y N≤lowEdge s) {a : ℝ} (a0 : 0≤a)
    (price : ∀p∈sourcePrimes (lowEdge s),0<centre k N i p ∧ parentWeight k N i s p≤a)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) (t : ZMod q) (xs : List (Option ℤ)) :
    0≤load (k:=k) (N:=N) i (lowEdge s) f Q r t xs ∧
    load (k:=k) (N:=N) i (lowEdge s) f Q r t xs≤a*observed k N i s Q r t (f Q r) xs := by
  by_cases unit : IsUnit (Q:ZMod N)
  · unfold load observed
    simp only [if_pos unit,sourceLoad,potential,points,mul_sum]
    have payEach := fun (v : ℕ×ℕ) (hv : v∈sourcePoints q (y N) (M N) (sourceWidth k N i) (lowEdge s) Q r t) =>
      sourceWeightCap yp a0 (centre k N i) (fun p hp=>(price p hp).1) (fun p hp=>(price p hp).2)
        (fun _ _ _=>True) t v hv xs
    refine ⟨sum_nonneg (fun v hv=>mul_nonneg (payEach v hv).1 (sourcePointUnit (f Q r) t v xs).1),
      sum_le_sum (fun v hv=>mul_le_mul_of_nonneg_right (payEach v hv).2 (sourcePointUnit (f Q r) t v xs).1)⟩
  · simp only [load,observed,if_neg unit,mul_zero,le_refl,and_self]

private theorem meanScale {Ω : Type*} (J : Law Ω) (Z L : Ω→ℝ) (B : Ω→Prop)
    {a : ℝ} (sub : ∀x,L x≤a*Z x) :
    J.mean (keep B L)≤a*J.mean (keep B Z) := by
  rw [←J.mean_scale]
  apply J.mono
  intro z _
  by_cases yes : B z
  · simpa only [keep,if_pos yes] using sub z
  · simp only [keep,if_neg yes,mul_zero,le_refl]

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(i : Fin 5) (s : ℕ),Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
    ∀(n : ℕ),n+2=mainDegree N → ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (_env : 0<envSize (M N)),
    let f:=base.form
    let u:=originalSampler k N large
    let ν:=markedMean u (M N) f (q:=q.val)
    let η:=LateMainSourceSelection.charge*(D N)^(-7*B N)
    ∀bad : ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop,
      incomingDebit (k:=k) (N:=N) u i (lowEdge s) f bad≤(D N)^(130:ℝ)/(q.val:ℝ)*
        (3*ν (fun Q r t xs=>if bad Q r t xs then 1 else 0)+6*sqrt η) := by
  filter_upwards [LateMainSourceCalibration.actual late rh grh,LateMainSourceSelection.both late rh grh,
    NativeLateMainMark.original late rh,actualGuards late,geometry]
    with N calibration select marks guards geo
  intro nz odd rough i s band q qc n deg G irr mon bd base large env f u ν η bad
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let P:=law k N (M N) (n+2) large env
  let R:=PhysicalRootedLaw.mark (q:=q.val) f
  let mass:=PhysicalRootedLaw.count P R (fun _=>1)
  let c:=scale k N i s q.val
  let Z:=fun Q r (t : ZMod q.val) xs=>observed k N i s Q r t (f Q r) xs
  let L:=load (k:=k) (N:=N) i (lowEdge s) f (q:=q.val)
  let B:=fun z : Tape×ZMod q.val=>bad z.1.1.1 z.1.1.2 z.2 z.1.2
  let b:=fun Q r (t : ZMod q.val) xs=>if bad Q r t xs then (1:ℝ) else 0
  obtain ⟨hn,ap,_,ac,prices⟩:=calibration i s band q qc
  let a:=ceilingWeight k N i s hn
  obtain ⟨_,mp,tail⟩:=select odd rough i s band q qc n deg irr mon bd base large env
  let J:=PhysicalRootedLaw.rooted P R mp
  have U : J.mean (keep B (lift Z))≤3*c*J.prob B+sqrt η*(2*c) :=
    (tail mp B (lift Z) (fun _=>le_rfl)).1
  have sub (z : Tape×ZMod q.val) : lift L z≤a*lift Z z :=
    (loadCap (f:=f) i s (guards i s band).tagAboveSmooth ap.le prices z.1.1.1 z.1.1.2 z.2 z.1.2).2
  have paid : J.mean (keep B (lift L))≤a*(3*c*J.prob B+sqrt η*(2*c)) :=
    (meanScale J (lift Z) (lift L) B sub).trans (mul_le_mul_of_nonneg_left U ap.le)
  have mEq : mass=ν (fun _ _ _ _=>1) :=
    NativeLateMainJointLaw.original (k:=k) (q:=q.val) large env f (fun _ _ _ _=>1)
  have m3 : mass≤3 := mEq ▸ (marks n deg q large f).2.1
  have event : J.prob B=ν b/mass := by
    change J.mean (lift b)=_
    exact (PhysicalRootedLaw.mean P R mp _).trans
      (congrArg (fun x : ℝ=>x/mass) (NativeLateMainJointLaw.original (k:=k) large env f b))
  let db:=incomingDebit (k:=k) (N:=N) u i (lowEdge s) f bad
  have loss : J.mean (keep B (lift L))=db/mass := by
    let T := fun Q r (t : ZMod q.val) xs=>if bad Q r t xs then L Q r t xs else 0
    change J.mean (lift T)=_
    exact (PhysicalRootedLaw.mean P R mp _).trans
      (congrArg (fun x : ℝ=>x/mass) (NativeLateMainJointLaw.original (k:=k) large env f T))
  have p0 : 0≤ν b := by
    have n0 : 0≤J.prob B := J.mean_nonneg (fun x _=>by
      change 0≤(if B x then (1:ℝ) else 0)
      split <;> norm_num)
    rw [event] at n0
    simpa only [zero_mul] using (le_div_iff₀ mp).mp n0
  rw [event,loss] at paid
  have massPos : 0<mass := mp
  have exactPaid : db≤(a*c)*(3*ν b+2*mass*sqrt η) :=
    ((div_le_iff₀ massPos).mp paid).trans_eq (by field_simp [massPos.ne'] <;> ring)
  have p3 : 3*ν b+2*mass*sqrt η≤3*ν b+6*sqrt η := by
    apply add_le_add_right
    have x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m3 (by norm_num : (0:ℝ)≤2)) (sqrt_nonneg η)
    norm_num at x
    exact x
  exact exactPaid.trans (mul_le_mul ac p3 (add_nonneg (mul_nonneg (by norm_num) p0)
    (mul_nonneg (mul_nonneg (by norm_num) mp.le) (sqrt_nonneg _)))
    (div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (Nat.cast_nonneg _)))

end LateMainSourceDebit
set_option linter.hashCommand false in
#print axioms LateMainSourceDebit.original
