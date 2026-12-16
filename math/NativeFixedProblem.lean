module

public import NativeMixedLedger

@[expose] public section

/-! Astra 6.2. Move concrete archived forms to fixed ambient atom types.
Only the finite image of the physical support contributes to a row. -/
noncomputable section
namespace NativeFixedProblem

open Polynomial Finset PublicComplete SelectedFieldColumns
open scoped Classical NumberField BigOperators
set_option maxHeartbeats 1500000

def extend {α β C : Type*} (e : α ↪ β) (f : α → C) (fallback : C) (b : β) : C :=
  if h : ∃ a, e a = b then f (Classical.choose h) else fallback

@[simp] theorem extend_image {α β C : Type*} (e : α ↪ β) (f : α → C)
    (fallback : C) (a : α) : extend e f fallback (e a) = f a := by
  unfold extend
  have h : ∃ x, e x = e a := ⟨a, rfl⟩
  rw [dif_pos h, e.injective (Classical.choose_spec h)]

variable {N : ℕ} {K : Type*} [Field K] [NumberField K] {I A J : Type*}

def reindex (P : Problem N K I J) (e : I ↪ A) : Problem N K A J where
  I := P.I.map e
  beta := P.beta
  f := P.f
  base := P.base
  G := P.G
  c := P.c
  A := P.A
  a := extend e P.a 0
  b := extend e P.b 1
  pos := extend e P.pos true
  m := extend e P.m 0
  r := P.r
  Au := P.Au
  x := extend e P.x 1
  keep := P.keep
  probes := P.probes

theorem prepared (P : Problem N K I J) (e : I ↪ A) (h : Prepared P) : Prepared (reindex P e) := by
  refine ⟨h.odd, h.au, ?_, h.gen, h.degrees, h.degree, h.perturbed, h.leading, h.binary, h.scaled,
    ?_, ?_, ?_, h.root, h.derivative, h.probeA, ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    simpa only [reindex, extend_image] using h.atoms j hj
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    simpa only [reindex, extend_image] using h.primitive j hj
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    simpa only [reindex, extend_image] using h.denom j hj
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    simpa only [reindex, extend_image] using h.nonzero j hj
  · intro q i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    simpa only [reindex, extend_image] using! h.probeUnits q j hj

@[simp] theorem usable (P : Problem N K I J) (e : I ↪ A) :
    SignedCertificates.Usable (reindex P e).beta (reindex P e).f (reindex P e).A
      (reindex P e).keep (reindex P e).probes ↔ SignedCertificates.Usable P.beta P.f P.A P.keep P.probes :=
  Iff.rfl

@[simp] theorem unit_at (P : Problem N K I J) (e : I ↪ A) (i : I) :
    (reindex P e).x (e i) = P.x i := extend_image _ _ _ _

@[simp] theorem norm_at (P : Problem N K I J) (e : I ↪ A) (i : I) :
    normN (reindex P e) (e i) = normN P i := by
  simp only [normN, reindex, extend_image]

@[simp] theorem label_at (P : Problem N K I J) (e : I ↪ A) (i : I) (p : ℕ) :
    label (reindex P e) (e i) p = label P i p := by
  simp only [label, reindex, extend_image]

@[simp] theorem slope_at (P : Problem N K I J) (e : I ↪ A) (i : I) (z : Label) :
    SelectedFieldColumns.slope (reindex P e) z (e i) ↔ SelectedFieldColumns.slope P z i := by
  simp only [SelectedFieldColumns.slope, reindex, extend_image]

@[simp] theorem ideal_at (P : Problem N K I J) (e : I ↪ A) (i : I) (z : Label) :
    idealWeight (reindex P e) z (e i) = idealWeight P z i := by
  simp only [idealWeight, norm_at, slope_at]

@[simp] theorem probe_at (P : Problem N K I J) (e : I ↪ A) (i : I) (p : J) :
    probeWeight (reindex P e) p (e i) = probeWeight P p i := by
  simp only [probeWeight, reindex, extend_image]
  exact ite_cond_congr rfl

theorem sameLabels (P : Problem N K I J) (e : I ↪ A) : labels (reindex P e) = labels P := by
  ext z
  simp only [labels, mem_filter, mem_biUnion, show (reindex P e).I = P.I.map e from rfl, mem_map]
  change ((∃ i : A, (∃ j ∈ P.I, e j=i) ∧
      z ∈ (normN (reindex P e) i).factorization.support.image (label (reindex P e) i)) ∧
      (PublicIdealParity.goodPrime P.g P.A z.1 ∧ P.keep z.1)) ↔ _
  constructor
  · rintro ⟨⟨i,⟨j,hj,rfl⟩,hit⟩,good⟩
    have same : label (reindex P e) (e j) = label P j := funext (label_at P e j)
    exact ⟨⟨j,hj,by simpa only [norm_at,same] using hit⟩,good⟩
  · rintro ⟨⟨j,hj,hit⟩,good⟩
    have same : label (reindex P e) (e j) = label P j := funext (label_at P e j)
    exact ⟨⟨e j,⟨j,hj,rfl⟩,by simpa only [norm_at,same] using hit⟩,good⟩

theorem atomProduct (P : Problem N K I J) (e : I ↪ A) (x : I → ℤ) :
    (∏ a ∈ (reindex P e).I, (reindex P e).x a ^ extend e x 0 a) = ∏ i ∈ P.I, P.x i ^ x i := by
  change (∏ a ∈ P.I.map e, (reindex P e).x a ^ extend e x 0 a) = _
  rw [Finset.prod_map]
  simp only [unit_at, extend_image]

theorem weighted_ideal (P : Problem N K I J) (e : I ↪ A) (x : I → ℤ) (z : Label) :
    SelectedColumnParity.row (reindex P e).I (idealWeight (reindex P e) z) (extend e x 0) =
      SelectedColumnParity.row P.I (idealWeight P z) x := by
  unfold SelectedColumnParity.row
  change (∑ a ∈ P.I.map e, _) = _
  rw [Finset.sum_map]
  simp only [ideal_at, extend_image]

theorem weighted_probe (P : Problem N K I J) (e : I ↪ A) (x : I → ℤ) (p : J) :
    SelectedColumnParity.row (reindex P e).I (probeWeight (reindex P e) p) (extend e x 0) =
      SelectedColumnParity.row P.I (probeWeight P p) x := by
  unfold SelectedColumnParity.row
  change (∑ a ∈ P.I.map e, _) = _
  rw [Finset.sum_map]
  simp only [probe_at, extend_image]

end NativeFixedProblem
