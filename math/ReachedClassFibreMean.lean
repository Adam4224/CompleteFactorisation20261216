module

public import ReachedProductMeanDraft
public import KalaiCompositeAmbient

@[expose] public section

/-! Astra 6.2. Integrate a success comparison on each nonempty private
sign fibre at the endpoints computed from one shared class. Empty endpoint
fibres make no contribution, including on inputs with many genera. -/
noncomputable section
namespace ReachedClassFibreMean
open ReachedProductMeanDraft KalaiCompositeRow KalaiCompositeAmbient KalaiCompositeHalving
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 6500
set_option maxRecDepth 15000

private theorem disintegrate {A B : Type*} [Fintype A] [Fintype B] (f : A→B)
    [∀b,Fintype {x // f x=b}] (g : A→ℝ) :
    (∑x : A,g x) = ∑b : B, ∑x : {x // f x=b}, g x.val := by
  let e := Equiv.sigmaFiberEquiv f
  calc _ = ∑ z : (Σ y, {x // f x=y}),g z.2.val :=
          (Fintype.sum_equiv e (fun x=>g x.2.val) g (fun _=>rfl)).symm
       _ = _ := by rw [←Finset.univ_sigma_univ, Finset.sum_sigma]

private theorem compare_fibre {A B : Type*} [Fintype A] (e : A≃B)
    (lo hi : A→ℝ) (l h : B→ℝ) (el : ∀a,lo a=l (e a)) (eh : ∀a,hi a=h (e a))
    (price : ∀[Fintype B][Nonempty B], avg l ≤ avg h) : (∑a,lo a) ≤ ∑a,hi a := by
  by_cases nonempty : Nonempty A
  · letI : Fintype B := Fintype.ofEquiv A e
    letI : Nonempty B := nonempty.map e
    rw [Fintype.sum_equiv e lo l el, Fintype.sum_equiv e hi h eh]
    exact (div_le_div_iff_of_pos_right
      (Nat.cast_pos.mpr (@Fintype.card_pos B _ inferInstance) : 0<(Fintype.card B:ℝ))).mp price
  · letI : IsEmpty A := not_nonempty_iff.mp nonempty
    simp

theorem original {u v : ℕ} [Fact (2<u)] [Fact (2<v)] {raw : ℕ} (I : Classes u v)
    (before after : (Fin raw→Classes u v)→ℝ)
    (hit : ∀ ends : Fin raw→Classes u v,
      ∀ [Fintype (RawFibre (canonical I) (canonical ∘ ends))]
        [Nonempty (RawFibre (canonical I) (canonical ∘ ends))],
      avg (fun r : RawFibre (canonical I) (canonical ∘ ends) => before (fun i=>(r i).val)) ≤
      avg (fun r : RawFibre (canonical I) (canonical ∘ ends) => after (fun i=>(r i).val))) :
    avg before ≤ avg after := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [disintegrate (endpointClasses I) before,disintegrate (endpointClasses I) after]
  apply Finset.sum_le_sum
  intro ends _
  let e : {t : Fin raw→Classes u v // endpointClasses I t=ends} ≃
      RawFibre (canonical I) (canonical ∘ ends) := fibreEquiv I ends
  apply compare_fibre e (fun t=>before t.val) (fun t=>after t.val) (fun r=>before (fun i=>(r i).val))
    (fun r=>after (fun i=>(r i).val)) (fun _=>rfl) (fun _=>rfl)
  intro finite live
  exact @hit ends finite live

end ReachedClassFibreMean
set_option linter.hashCommand false in
#print axioms ReachedClassFibreMean.original
