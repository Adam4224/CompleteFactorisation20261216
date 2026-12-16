module

public import BitTapeDraw
public import BitZFair

@[expose] public section

/-! Splitting the actual fair stream into one bit and an independent
infinite suffix, then into arbitrary finite blocks at arbitrary offsets. -/
noncomputable section
namespace BitTape.Fair
open MeasureTheory
open BitZFair (coin law coin_mass)
open Draw (Covers)

def drop (p : ℕ) (w : Stream) : Stream := fun i => w (p+i)

theorem measurable_drop (p : ℕ) : Measurable (drop p) :=
  Measurable.of_eval fun i => measurable_pi_apply (p+i)

theorem drop_law (p : ℕ) : law.map (drop p) = law := by
  apply Measure.eq_infinitePi
  intro s t ht
  let f : ℕ → ℕ := fun i => p+i
  have cancel (i : ℕ) : p+i-p=i := by omega
  have inj : Function.Injective f := fun _ _ => Nat.add_left_cancel
  have canc (i : ℕ) : t (f i-p)=t i := congrArg (fun u => (t u : Set Bool)) (cancel i)
  have pre : drop p ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.image f) : Set ℕ) (fun i => t (i-p)) := by
    ext w
    constructor
    · intro h j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      change w (f i) ∈ t (f i-p)
      rw [canc];exact h i hi
    · intro h i hi
      have h' := h (f i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
      change w (f i) ∈ t (f i-p) at h'
      rw [canc] at h';exact h'
  rw [Measure.map_apply (measurable_drop p) (.pi s.countable_toSet (fun i _ => ht i)),pre]
  unfold BitZFair.law
  rw [Measure.infinitePi_pi _ (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact ht _),Finset.prod_image inj.injOn]
  exact Finset.prod_congr rfl (fun i _ => congrArg coin (canc i))

def cons (z : Bool × Stream) : Stream
  | 0 => z.1
  | i+1 => z.2 i

theorem measurable_cons : Measurable cons := by
  apply Measurable.of_eval
  rintro (_|i)
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

theorem cons_law : (coin.prod law).map cons = law := by
  apply Measure.eq_infinitePi
  intro s t ht
  let T : Set Bool := if 0∈s then t 0 else Set.univ
  let r := (s.erase 0).image Nat.pred
  have hr (i : ℕ) : i ∈ r ↔ i+1 ∈ s := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hz,hs⟩ := Finset.mem_erase.mp hj
      rwa [show j.pred+1=j from Nat.succ_pred_eq_of_ne_zero hz]
    · intro h
      exact Finset.mem_image.mpr ⟨i+1,Finset.mem_erase.mpr ⟨by omega,h⟩,rfl⟩
  have pre : cons ⁻¹' Set.pi (s : Set ℕ) t =
      T ×ˢ Set.pi (r : Set ℕ) (fun i => t (i+1)) := by
    ext z
    constructor
    · intro h
      refine ⟨?_,fun i hi => h (i+1) ((hr i).mp hi)⟩
      unfold T
      split
      · exact h 0 (by assumption)
      · exact Set.mem_univ _
    · rintro ⟨a,b⟩ (_|i) hi
      · simpa only [T,ite_eq_left (show 0∈s from hi),cons] using a
      · exact b i ((hr i).mpr hi)
  have re : r.image Nat.succ = s.erase 0 := by
    ext i
    cases i <;> simp [hr]
  rw [Measure.map_apply measurable_cons (.pi s.countable_toSet (fun i _ => ht i)),pre,Measure.prod_prod]
  unfold BitZFair.law
  rw [Measure.infinitePi_pi _ (fun i hi => ht (i+1))]
  have prod : (∏ i ∈ r,coin (t (i+1))) = ∏ i ∈ s.erase 0,coin (t i) := by
    rw [←re,Finset.prod_image Nat.succ_injective.injOn]
  rw [prod]
  by_cases h : 0∈s
  · rw [show T=t 0 by simp [T,h]]
    exact Finset.mul_prod_erase s (fun i => coin (t i)) h
  · rw [show T=Set.univ by simp only [T,ite_eq_right h],measure_univ,one_mul,Finset.erase_eq_of_notMem h]

end BitTape.Fair
#print axioms BitTape.Fair.cons_law
#print axioms BitTape.Fair.drop_law
