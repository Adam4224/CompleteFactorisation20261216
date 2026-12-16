module

public import BitGenusThetaPoles

@[expose] public section

/-! Recover the required dimension upper bounds and separation from the
degree of the divisor of a function. Count on disjoint pairs exchanged by
the reflection. The anti-invariant part already has five forced zeros. -/
noncomputable section
namespace BitGenusThetaSections
open Module BitGenusGeometricMark
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {U K : Type} [Field K] {i : U → U} {x : U → K}

def ZeroBound (V : Submodule K (U → K)) (n : ℕ) :=
  ∀ g ∈ V, ∀ (α : Type) [Finite α] (j : α → U), Function.Injective j →
    n < Nat.card α → (∀ a, g (j a) = 0) → g = 0

structure Samples (i : U → U) (m : ℕ) where
  u : Fin m → U
  free : ∀ j, i (u j) ≠ u j
  inj : Function.Injective u
  apart : ∀ j k, i (u j) ≠ u k

omit [Field K] in
theorem Cover.samples [Infinite K] (H : Cover x i) (m : ℕ) : Nonempty (Samples i m) := by
  let A := {t : K | ∃ u, x u = t ∧ i u ≠ u}
  let : Infinite A := H.many.to_subtype
  let t := Infinite.natEmbedding A
  choose u eq ne using (fun j : Fin m => (t j.val).property)
  have uniq (j k : Fin m) (e : x (u j) = x (u k)) : j = k := by
    rw [eq,eq] at e
    exact Fin.ext (t.injective (Subtype.ext e))
  refine ⟨⟨u,ne,fun _ _ h => uniq _ _ (congrArg x h),fun j k h => ?_⟩⟩
  have e := uniq j k ((H.same _).symm.trans (congrArg x h))
  exact ne j (e.symm ▸ h)

variable {m n : ℕ} (H : Cover x i) (V : Submodule K (U → K)) (Z : ZeroBound V n)
  (stable : ∀ g ∈ V, g ∘ i ∈ V)

namespace Samples
def both (S : Samples i m) (z : Fin m × Bool) := if z.2 then i (S.u z.1) else S.u z.1

variable (S : Samples i m)
omit [Field K] in
include H in
theorem inject : Function.Injective S.both := by
  rintro ⟨j,_|_⟩ ⟨k,_|_⟩ <;> simp only [both,ite_true,Bool.false_eq_true,ite_false,Prod.mk.injEq]
  · exact fun e => ⟨S.inj e,trivial⟩
  · exact fun e => (S.apart k j e.symm).elim
  · exact fun e => (S.apart j k e).elim
  · exact fun e => ⟨S.inj (H.square.injective e),trivial⟩

omit [Field K] in
include H in
theorem free_both (z) : i (S.both z) ≠ S.both z := by
  unfold both
  split
  · exact fun h => S.free _ (H.square.injective h)
  · exact S.free _

include H Z in
theorem even_zero (g : U → K) (hg : g ∈ V) (ev : ∀ u, g (i u) = g u)
    (many : n < m*2) (van : ∀ j, g (S.u j) = 0) : g = 0 := by
  apply Z g hg _ S.both (S.inject H)
  · simpa [Nat.card_prod,Nat.card_eq_fintype_card] using many
  · intro a
    unfold both
    split <;> simp only [ev,van]

include H Z in
theorem odd_zero (g : U → K) (hg : g ∈ V) (fx : ∀ u, i u = u → g u = 0)
    (many : n < m*2+5) (van : ∀ j, g (S.u j) = 0) (van' : ∀ j, g (i (S.u j)) = 0) :
    g = 0 := by
  let : Finite {u // i u = u} := (Nat.card_ne_zero.mp (by rw [H.five]; decide)).2
  let a : (Fin m × Bool) ⊕ {u // i u = u} → U := Sum.elim S.both Subtype.val
  apply Z g hg _ a
  · rintro (z|z) (w|w) e
    · exact congrArg Sum.inl (S.inject H e)
    · have eq : S.both z = w.val := e
      exact (S.free_both H z (eq.symm ▸ w.property)).elim
    · have eq : S.both w = z.val := Eq.symm e
      exact (S.free_both H w (eq.symm ▸ z.property)).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  · rw [Nat.card_sum,H.five,Nat.card_prod]
    simpa [Nat.card_eq_fintype_card] using many
  · rintro (z|z)
    · change g (S.both z) = 0
      unfold both
      split <;> simp only [van,van']
    · exact fx _ z.property

def evals : V →ₗ[K] (Fin m → K) := LinearMap.pi (fun j => atOne V (S.u j))
def diffs : V →ₗ[K] (Fin m → K) :=
  LinearMap.pi (fun j => atOne V (i (S.u j)) - atOne V (S.u j))

include H Z stable in
theorem invariant (g : V) (many : n < m*2+5) (van : S.diffs V g = 0) :
    ∀ u, g.val (i u) = g.val u := by
  have d (j) : g.val (i (S.u j)) - g.val (S.u j) = 0 := congrFun van j
  have e : g.val ∘ i - g.val = 0 := by
    apply S.odd_zero H V Z _ (V.sub_mem (stable _ g.property) g.property) _ many d
    · intro j
      change g.val (i (i (S.u j))) - g.val (i (S.u j)) = 0
      rw [H.square,sub_eq_zero.mpr (sub_eq_zero.mp (d j)).symm]
    · intro u hu
      simp [hu]
  exact fun u => congrFun (sub_eq_zero.mp e) u

end Samples

variable [Infinite K]
include H Z stable in
theorem dimension {l : ℕ} (first : n < m*2) (second : n < l*2+5) :
    Module.Finite K V ∧ finrank K V ≤ m+l := by
  obtain ⟨S⟩ := H.samples m
  obtain ⟨T⟩ := H.samples l
  let f := (S.evals V).prod (T.diffs V)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro g e
    have a : S.evals V g = 0 := congrArg Prod.fst e
    have b : T.diffs V g = 0 := congrArg Prod.snd e
    exact Subtype.ext (S.even_zero H V Z _ g.property (T.invariant H V Z stable g second b)
      first (fun j => congrFun a j))
  refine ⟨Module.Finite.of_injective f inj,?_⟩
  simpa only [finrank_prod,finrank_fin_fun,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective (f := f) inj

include H stable in
theorem separates_five (h : ZeroBound V 5) (dim : 4 ≤ finrank K V) (u : U) (ne : i u ≠ u) :
    ∃ g ∈ V, g (i u) ≠ g u := by
  by_contra! no
  obtain ⟨S⟩ := H.samples 3
  let T : Samples i 1 := ⟨fun _ => u,fun _ => ne,fun _ _ _ => Subsingleton.elim _ _,fun _ _ => ne⟩
  have inj : Function.Injective (S.evals V) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro g e
    have van : T.diffs V g = 0 := funext fun _ => sub_eq_zero.mpr (no _ g.property)
    exact Subtype.ext (S.even_zero H V h _ g.property (T.invariant H V h stable g (by decide) van)
      (by decide) (fun j => congrFun e j))
  have le := LinearMap.finrank_le_finrank_of_injective (f := S.evals V) inj
  rw [finrank_fin_fun] at le
  omega

end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.dimension
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.separates_five
