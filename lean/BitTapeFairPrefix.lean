module

public import BitTapeFairCylinder

@[expose] public section

/-! Any event determined by the first q bits is independent of the
whole suffix starting at q. The finite cut partition is that of BitZFair. -/
noncomputable section
namespace BitTape.Fair
open MeasureTheory
open BitZFair (law cut part)
open Draw (Covers)

def Determined (q : ℕ) (E : Set Stream) :=
  ∀ w v : Stream, (∀ i<q, w i=v i) → w ∈ E → v ∈ E

variable {q : ℕ} {E S : Set Stream}

theorem covers_ofFn (w : Stream) (p : ℕ) (x : Fin q → Bool) :
    Covers w p (List.ofFn x) ↔ cut q (drop p w)=x := by
  induction q generalizing p with
  | zero => exact iff_of_true True.intro (funext (fun i => i.elim0))
  | succ n ih =>
    rw [List.ofFn_succ,Covers,ih]
    constructor
    · rintro ⟨a,b⟩
      funext i
      refine Fin.cases a (fun j => ?_) i
      have h := congrFun b j
      simp only [cut,drop,Fin.val_succ] at h ⊢
      rwa [show p+(j.val+1)=p+1+j.val by omega]
    · intro h
      constructor
      · exact congrFun h 0
      · funext j
        have t := congrFun h j.succ
        simp only [cut,drop,Fin.val_succ] at t ⊢
        rwa [show p+1+j.val=p+(j.val+1) by omega]

theorem part_eq (x : Fin q → Bool) : part x = cylinder 0 (List.ofFn x) := by
  ext w
  change cut q w=x ↔ Covers w 0 (List.ofFn x)
  rw [covers_ofFn,show drop 0 w=w by funext i; simp [drop]]

theorem part_tail (x : Fin q → Bool) (hs : MeasurableSet S) :
    law.real (part x ∩ drop q ⁻¹' S) = law.real (part x)*law.real S := by
  have h := withTail_mass 0 (List.ofFn x) hs
  rw [withTail,List.length_ofFn,Nat.zero_add,←part_eq] at h
  rw [h,BitZFair.mass]

theorem Determined.partition (h : Determined q E) :
    ∃ K : Finset (Fin q → Bool), E = ⋃ x ∈ K, part x := by
  classical
  refine ⟨Finset.univ.filter (fun x => ∃ w ∈ E,cut q w=x),?_⟩
  ext w
  simp only [Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and,part,Set.mem_ofPred_eq]
  constructor
  · intro hw
    exact ⟨_,⟨w,hw,rfl⟩,rfl⟩
  · rintro ⟨x,⟨v,hv,eq⟩,eq'⟩
    exact h v w (fun i hi => congrFun (eq.trans eq'.symm) ⟨i,hi⟩) hv

theorem Determined.measurable (h : Determined q E) : MeasurableSet E := by
  obtain ⟨K,rfl⟩ := h.partition
  exact MeasurableSet.biUnion K.countable_toSet fun x _ => BitZFair.measurable_part x

theorem Determined.independent (h : Determined q E) (hs : MeasurableSet S) :
    law.real (E ∩ drop q ⁻¹' S) = law.real E * law.real S := by
  obtain ⟨K,rfl⟩ := h.partition
  have hd : (K : Set (Fin q → Bool)).PairwiseDisjoint part := by
    intro a _ b _ ne
    apply Set.disjoint_left.mpr
    intro w ha hb
    exact ne ((show cut q w=a from ha).symm.trans hb)
  have hd' : (K : Set (Fin q → Bool)).PairwiseDisjoint (fun x => part x ∩ drop q ⁻¹' S) :=
    fun _ ha _ hb ne => (hd ha hb ne).mono Set.inter_subset_left Set.inter_subset_left
  have eq : (⋃ x ∈ K, part x) ∩ drop q ⁻¹' S = ⋃ x ∈ K, part x ∩ drop q ⁻¹' S := by
    simp only [Set.iUnion_inter]
  rw [eq,measureReal_biUnion_finset hd' (fun x _ =>
    (BitZFair.measurable_part x).inter (measurable_drop _ hs)),
    measureReal_biUnion_finset hd (fun x _ => BitZFair.measurable_part x),Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => part_tail x hs

theorem Determined.mass (h : Determined q E) (hs : MeasurableSet S) :
    law (E ∩ drop q ⁻¹' S) = law E * law S := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  exact h.independent hs

end BitTape.Fair
#print axioms BitTape.Fair.Determined.mass
