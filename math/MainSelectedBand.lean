module

public import MainMarkedFibreIntegration

@[expose] public section

/-! Astra 6.2. Incidences retained by a public decision may depend on
the full coefficient tape used to make the parent and all its children. -/
noncomputable section
namespace MainSelectedBand
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

abbrev MarkFunction (q : ℕ) (α : Type*) := ℕ→ℕ→ZMod q→List (Option ℤ)→α
abbrev PointMask (q : ℕ) := ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→Prop

def selected {n e q : ℕ} (N : ℕ) (θ : ℝ) (A : BaseFamily N n) (o : Request (next N e θ))
    (keep : PointMask q) : MarkFunction q ℝ := fun Q r s xs =>
  ∑v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
    if keep Q r s v xs then (test o).read
      (FifthChildPointCase.value q Q r (fieldForm A Q r) v (PhysicalFiniteSampler.decode (n+2) xs)) else 0

theorem subcount {n e q : ℕ} (N : ℕ) (θ : ℝ) (A : BaseFamily N n) (o : Request (next N e θ))
    (keep : PointMask q) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :
    selected N θ A o keep Q r s xs ≤ MainOriginalFibreMoment.hits N θ A o Q r s
      (PhysicalFiniteSampler.decode (n+2) xs) := by
  apply sum_le_sum
  intro v _
  split
  · exact le_rfl
  · exact ((test o).unit _).1

/-- Any event and any subset of occurrences on the very same public tape.
The only exceptional payment is the upper squared excess of the full count. -/
theorem debit {d q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form d)
    (Z S : MarkFunction q ℝ) (bad : MarkFunction q Prop) (k t : ℝ) (tp : 0<t)
    (sub : ∀Q r s xs,S Q r s xs≤Z Q r s xs) :
    let cap := fun Q r s xs => max (Z Q r s xs-k) 0
    markedMean u M f (fun Q r s xs => if bad Q r s xs then S Q r s xs else 0) ≤
      k*markedMean u M f (fun Q r s xs => if bad Q r s xs then 1 else 0)+
      (t*markedMean u M f (fun _ _ (_ : ZMod q) _ => 1)+
      (1/t)*markedMean u M f (fun Q r s xs => (cap Q r s xs)^2)) := by
  intro cap
  rw [←scaleOnMarks,←scaleOnMarks,←scaleOnMarks,←addOnMarks,←addOnMarks]
  apply orderedOnMarks
  intro Q _ r _ s xs _
  have z := sub Q r s xs
  let x := cap Q r s xs
  have xlo : Z Q r s xs-k≤x := le_max_left _ _
  have y : x≤t+(1/t)*x^2 := by
    calc
      x ≤ (t*t+x^2)/t := (le_div_iff₀ tp).mpr (by nlinarith only [sq_nonneg (t-x),sq_nonneg t,sq_nonneg x])
      _ = _ := by field_simp [tp.ne']
  by_cases h : bad Q r s xs
  · simp only [if_pos h,mul_one]
    linarith only [z,xlo,y]
  · simp only [if_neg h,mul_zero,zero_add,mul_one]
    exact add_nonneg tp.le (mul_nonneg (div_nonneg zero_le_one tp.le) (sq_nonneg _))

theorem sumOnMarks {ι : Type*} {d M q : ℕ} [NeZero q] (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form d) (S : Finset ι) (g : ι→MarkFunction q ℝ) :
    markedMean u M f (fun Q r s xs => ∑j∈S,g j Q r s xs)=∑j∈S,markedMean u M f (g j) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have z := scaleOnMarks u M f 0 (fun _ _ (_ : ZMod q) _ => (1:ℝ))
    simpa only [zero_mul] using z
  | @insert j S h ih =>
    simp only [sum_insert h,addOnMarks,ih]

end MainSelectedBand
#print axioms MainSelectedBand.debit
