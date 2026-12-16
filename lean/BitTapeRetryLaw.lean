module

public import BitTapeRetryBody

@[expose] public section

/-! A watchdog failure and its variable-length suffix. The pushforward
of the restricted failure law is a scalar multiple of the fair law. -/
noncomputable section
namespace BitTape.Retry
open MeasureTheory BitZFair
open scoped Function ENNReal
open Fair (Determined drop)
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool)
    (x : Watch.Inner I Q) (n : ℕ)

def failure : Set Stream := {w | ¬good M accept x n w}

def failAt (q : ℕ) : Set Stream :=
  {w | (M.after x n w).cursor=q ∧ ¬good M accept x n w}

theorem determined (q : ℕ) : Determined q (failAt M accept x n q) := by
  rintro w v h ⟨e,f⟩
  have same := M.path_agree x n w v (by rw [e];exact h) n le_rfl
  exact ⟨same.symm ▸ e,by unfold good;rw [←same];exact f⟩

theorem fail_eq : failure M accept x n = ⋃ q, failAt M accept x n q := by
  ext w
  simp only [failure,failAt,Set.mem_ofPred_eq,Set.mem_iUnion]
  exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,_,h⟩ => h⟩

theorem failure_measurable : MeasurableSet (failure M accept x n) := by
  rw [fail_eq]
  exact MeasurableSet.iUnion fun q => (determined M accept x n q).measurable

theorem good_measurable : MeasurableSet {w | good M accept x n w} := by
  exact (show (failure M accept x n)ᶜ={w | good M accept x n w} by ext w; simp [failure]) ▸
    (failure_measurable M accept x n).compl

theorem next_measurable : Measurable (nextStream M x n) := by
  intro S hs
  have e : nextStream M x n ⁻¹' S =
      ⋃ q : ℕ, {w | (M.after x n w).cursor=q} ∩ drop q ⁻¹' S := by
    ext w
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨q,rfl,h⟩;exact h⟩
  rw [e]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.inter _ (Fair.measurable_drop _ hs)
  apply Determined.measurable (q:=q)
  intro w v h a
  change (M.after x n w).cursor=q at a
  change (M.after x n v).cursor=q
  rw [←M.path_agree x n w v (by rw [a];exact h) n le_rfl,a]

theorem fail_disjoint : Pairwise (Disjoint on failAt M accept x n) := by
  intro p q ne
  apply Set.disjoint_left.mpr
  intro w a b
  exact ne (a.1.symm.trans b.1)

theorem fail_tail {S : Set Stream} (hs : MeasurableSet S) :
    law (failure M accept x n ∩ nextStream M x n ⁻¹' S) =
      law (failure M accept x n) * law S := by
  have e : failure M accept x n ∩ nextStream M x n ⁻¹' S =
      ⋃ q, failAt M accept x n q ∩ drop q ⁻¹' S := by
    ext w
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,failAt,Set.mem_ofPred_eq]
    exact ⟨fun ⟨h,g⟩ => ⟨_,⟨rfl,h⟩,g⟩,by rintro ⟨q,⟨rfl,h⟩,g⟩;exact ⟨h,g⟩⟩
  rw [e,fail_eq,Fair.history_mass (fail_disjoint M accept x n) (determined M accept x n) hs]

theorem fail_map : (law.restrict (failure M accept x n)).map (nextStream M x n) =
    law (failure M accept x n) • law := by
  ext S hs
  rw [Measure.map_apply (next_measurable M x n) hs,
    Measure.restrict_apply (next_measurable M x n hs),Set.inter_comm,fail_tail M accept x n hs,
    smul_apply,smul_eq_mul]

theorem fail_charge {f : Stream → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in failure M accept x n, f (nextStream M x n w) ∂law) =
      law (failure M accept x n) * ∫⁻ w, f w ∂law := by
  rw [←lintegral_map hf (next_measurable M x n),fail_map,lintegral_smul_measure,smul_eq_mul]

end BitTape.Retry
#print axioms BitTape.Retry.fail_charge
