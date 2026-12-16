module

public import NativeRoutedMarkMass
public import MainRoutedEarlyExcess
public import NativeJointRoutedBound

@[expose] public section

/-! Astra 6.2. Exact square transport and physical marked-law integration. -/
noncomputable section
namespace NativeRoutedMomentTools
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational OriginalSignedRootTape
open FifthIncomingAllPrimes (Incoming incomingData incomingRootGuard)
open FifthIncomingPublic (markedMean originalSampler)
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem squares4 (a b c d : ℝ) : (a+b+c+d)^2≤4*(a^2+b^2+c^2+d^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

theorem scaleSquare {d j σ : ℕ} (E : Set (Fin d→ℤ)) (S : ℝ) (S0 : 0<S)
    (U : (Fin d→ℤ)→ℝ) (τ : ℝ)
    (h : finiteMean j σ E (fun x=>|U x/S-1|^2)≤τ) :
    finiteMean j σ E (fun x=>(U x-S)^2)≤τ*S^2 := by
  have scale : (fun x=>(U x-S)^2)=(fun x=>S^2*|U x/S-1|^2) := by
    funext x
    rw [sq_abs,show U x/S-1=(U x-S)/S by field_simp [S0.ne'],div_pow]
    field_simp [S0.ne']
  rw [scale,OriginalMainProxyMoment.rootMeanScale]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (mul_comm _ _)

/-- Lift any true conditional square bound through the physical bounded tape
and actual rational environment. There is one mark-likelihood debit. -/
theorem conditionalOnMarks {N n q : ℕ} [Fact q.Prime]
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (T : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ)
    (G : ℕ→ℕ→ZMod q→ℝ) (g0 : ∀Q r t,0≤G Q r t)
    (h : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t,admissible q Q r t →
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
      let σ := ShortScorePhysicalWidth.sigma N
      0<finiteMass N.size σ E ∧ (q:ℝ)*finiteMass N.size σ E≤3 ∧ finiteMean N.size σ E (T Q r t)≤G Q r t) :
    markedMean (originalSampler N large sp) (M N) f
      (fun Q r t xs=>T Q r t (PhysicalFiniteSampler.decode (n+2) xs))≤
      3*FifthChildRationalGrid.markedMean q (M N) G := by
  let E := fun Q r (t : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
  let σ := ShortScorePhysicalWidth.sigma N
  rw [OriginalMainCountAtPrintedStep.publicTape large sp f T,
    ←OriginalMainLocalCount.sameTape E T (fun Q hQ r hr t ht=>(h Q hQ r hr t ht).1),
    ←FifthChildRationalGrid.markedScale]
  apply FifthChildRationalGrid.markedMono
  intro Q hQ r hr t ht
  have H := h Q hQ r hr t ht
  change ((q:ℝ)*finiteMass N.size σ (E Q r t))*finiteMean N.size σ (E Q r t) (T Q r t)≤_
  rw [mul_comm ((q:ℝ)*finiteMass N.size σ (E Q r t)),mul_comm (3:ℝ)]
  exact mul_le_mul H.2.2 H.2.1 (mul_nonneg (Nat.cast_nonneg _) H.1.le) (g0 Q r t)

theorem actualRoot (N n q : ℕ) [Fact q.Prime] (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (likelihood : ∀Q r t,admissible q Q r t →
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
      let a := finiteMass N.size (ShortScorePhysicalWidth.sigma N) E
      1/(4*(q:ℝ))≤a ∧ (q:ℝ)*a≤3) :
    ∀Q r t,admissible q Q r t →
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
      let a := finiteMass N.size (ShortScorePhysicalWidth.sigma N) E
      0<a ∧ (q:ℝ)*a≤3 := by
  intro Q r t ht E a
  have m := likelihood Q r t ht
  have p : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  exact ⟨(div_pos zero_lt_one (mul_pos (by norm_num) p)).trans_le m.1,m.2⟩

/-- The full weighted denominator projection, in the same raw rooted law
as the observed incoming count. -/
theorem rationalEnergy (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),Bands N j s → n+2=mainDegree N →
    ∀q : Incoming N,q.val≤childCeiling N j →
    ∀(w : ℕ→ℝ),(∀b∈childDenominators (sourceWidth N j),|w b|≤1) →
    ∀(f : ℕ→ℕ→FieldIncidences.Form (n+2)) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let m := sourceReference q.val (y N) (M N) (sourceWidth N j) (lowEdge s)
    @markedMean (originalSampler N large sp) _ q.val ⟨(incomingData q).1.ne_zero⟩
      (M N) f (fun Q r (t : ZMod q.val) _=>
      (NativeWeightedRoutedTail.discrepancy q.val (y N) (M N) (sourceWidth N j) (lowEdge s) w Q r t)^2)≤
      12*m^2/(FifthOwnRationalPopulation.mesh N:ℝ)^2 := by
  filter_upwards [NativeWeightedRoutedTail.energy rh grh,MainRoutedMarked.actualRootLikelihood,incomingRootGuard]
    with N fit root guard
  intro j s n band deg q qY w weights f large sp m
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let G := fun Q r (t : ZMod q.val)=>
    (NativeWeightedRoutedTail.discrepancy q.val (y N) (M N) (sourceWidth N j) (lowEdge s) w Q r t)^2
  have hroot := actualRoot N n q.val f (fun Q r t ht=>root j n q.val Q r deg (guard q).1 qY (f Q r) t ht)
  have a := MainRoutedEarlyExcess.rationalOnMarks (M:=M N) large sp f G (fun _ _ _=>sq_nonneg _)
    (fun Q _ r _ t ht=>hroot Q r t ht)
  have b := fit j s band q qY w weights
  exact a.trans ((mul_le_mul_of_nonneg_left b (by norm_num)).trans_eq (by ring))

end NativeRoutedMomentTools
