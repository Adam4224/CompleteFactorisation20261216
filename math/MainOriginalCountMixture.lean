module

public import MainOriginalCountExcess

@[expose] public section

/-! Astra 6.2. Sum the actual weighted octave upper excesses on a single
original finite public field, allowing an adaptive mask on the incoming count. -/
noncomputable section
namespace MainOriginalCountMixture

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalMainLocalCount FifthIncomingPublic
open scoped Classical Topology BigOperators

set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

private theorem markedSum {ι : Type*} {n q : ℕ} [NeZero q] (u : Sampler) (M : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (J : Finset ι)
    (g : ι→ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    markedMean u M f (fun Q r s xs => ∑j∈J,g j Q r s xs)=
      ∑j∈J,markedMean u M f (g j) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa only [zero_mul] using (scaleOnMarks (q:=q) u M f 0 (fun _ _ _ _ => (1:ℝ)))
  | @insert j J hj ih =>
    simp only [sum_insert hj,addOnMarks,ih]

private theorem weightedSquare {ι : Type*} (J : Finset ι) (a l x : ι→ℝ)
    (a0 : ∀j∈J,0≤a j) (lp : ∀j∈J,0<l j) :
    (∑j∈J,a j*x j)^2≤(∑j∈J,a j*l j)*(∑j∈J,(a j/l j)*(x j)^2) := by
  let f := fun j => sqrt (a j*l j)
  let g := fun j => f j*(x j/l j)
  have cross : (∑j∈J,f j*g j)=∑j∈J,a j*x j := by
    apply sum_congr rfl
    intro j hj
    have h := sq_sqrt (mul_nonneg (a0 j hj) (lp j hj).le)
    change f j*(f j*(x j/l j))=a j*x j
    calc
      _ = (f j)^2*(x j/l j) := by ring
      _ = (a j*l j)*(x j/l j) := by rw [show (f j)^2=a j*l j from h]
      _ = _ := by
        field_simp [(lp j hj).ne']
  have ff : (∑j∈J,(f j)^2)=∑j∈J,a j*l j :=
    sum_congr rfl (fun j hj => sq_sqrt (mul_nonneg (a0 j hj) (lp j hj).le))
  have gg : (∑j∈J,(g j)^2)=∑j∈J,(a j/l j)*(x j)^2 := by
    apply sum_congr rfl
    intro j hj
    change (f j*(x j/l j))^2=_
    rw [mul_pow,show (f j)^2=a j*l j from sq_sqrt (mul_nonneg (a0 j hj) (lp j hj).le)]
    field_simp [(lp j hj).ne']
  have cs := Finset.sum_mul_sq_le_sq_mul_sq J f g
  rwa [cross,ff,gg] at cs

/-- The mode at each index can be its actual weighted complete octave.
The observable may depend on the entire shared field and be dominated
by the weighted sum only on public marks. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀ A : BaseFamily N n,∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    ∀ J : Finset ℕ, ∀ o : ℕ→Mode e (next N e θ) ω ω0,∀ a : ℕ→ℝ,
    (∀j∈J,0≤a j) →
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let l := fun j => m*envelope N q V (o j).ask
    let b := ∑j∈J,a j*l j
    let Z := fun j => MainOriginalFibreMoment.hits (e:=e) (q:=q) N θ A (o j).ask
    let u := originalSampler N large sp
    ∀ I : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ,
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s xs,marked Q r (fieldForm A Q r) s xs →
      I Q r s xs≤∑j∈J,a j*Z j Q r s (PhysicalFiniteSampler.decode (n+2) xs)) →
    markedMean u (M N) (fieldForm A) (fun Q r s xs => (max (I Q r s xs-(D N)^(17001:ℝ)*b) 0)^2)≤
      5*(D N)^(-7*B N)*b^2 := by
  filter_upwards [MainOriginalCountExcess.original rh grh ω ω0,MainInternalRational.referenceFloor rh]
    with N each floor
  intro n e q deg elo ehi pr qlo qhi rough θ A large sp J o a a0 V m l b Z u I cover
  letI : Fact q.Prime := ⟨pr⟩
  let f := fieldForm A
  let K := (D N)^(17001:ℝ)
  let err := 5*(D N)^(-7*B N)
  let X := fun j Q r s xs =>
    max (Z j Q r s (PhysicalFiniteSampler.decode (n+2) xs)-K*l j) 0
  have mp : 0<m := (exp_pos _).trans_le (floor e q elo ehi pr qlo qhi)
  have lpos (j : ℕ) : 0<l j := mul_pos mp ((exp_pos _).trans_le (floorEnvelope N q V (o j).ask))
  have b0 : 0≤b := sum_nonneg (fun j hj => mul_nonneg (a0 j hj) (lpos j).le)
  have point (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (s : ZMod q) (xs : List (Option ℤ)) (hm : marked Q r (f Q r) s xs) :
      (max (I Q r s xs-K*b) 0)^2≤b*(∑j∈J,(a j/l j)*(X j Q r s xs)^2) := by
    let x := PhysicalFiniteSampler.decode (n+2) xs
    have upper := sum_le_sum (s:=J) (fun j hj =>
      mul_le_mul_of_nonneg_left (show Z j Q r s x-K*l j≤X j Q r s xs from le_max_left _ _) (a0 j hj))
    have distributive : (∑j∈J,a j*(Z j Q r s x-K*l j))=(∑j∈J,a j*Z j Q r s x)-K*b := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    rw [distributive] at upper
    have z := (sub_le_sub_right (cover Q hQ r hr s xs hm) (K*b)).trans upper
    have s0 := sum_nonneg (s:=J) (fun j hj => mul_nonneg (a0 j hj) (show 0≤X j Q r s xs from le_max_right _ _))
    have sq := pow_le_pow_left₀ (le_max_right _ _) (max_le z s0) 2
    exact sq.trans (weightedSquare J a l (fun j => X j Q r s xs) a0 (fun j _ => lpos j))
  have compare := orderedOnMarks u (M N) f _ _ point
  rw [scaleOnMarks,markedSum] at compare
  have term (j : ℕ) (hj : j∈J) :
      markedMean u (M N) f (fun Q r s xs => (a j/l j)*(X j Q r s xs)^2)≤err*(a j*l j) := by
    rw [scaleOnMarks]
    have h := (each n e q deg elo ehi pr qlo qhi rough (o j) A large sp).1
    have z := mul_le_mul_of_nonneg_left h (div_nonneg (a0 j hj) (lpos j).le)
    change (a j/l j)*markedMean u (M N) f (fun Q r s xs => (X j Q r s xs)^2)≤_
    refine z.trans_eq ?_
    change (a j/l j)*(err*(l j)^2)=err*(a j*l j)
    field_simp [(lpos j).ne']
  apply compare.trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum term) b0).trans_eq
  rw [←mul_sum]
  change b*(err*b)=err*b^2
  ring

end MainOriginalCountMixture

#print axioms MainOriginalCountMixture.original
