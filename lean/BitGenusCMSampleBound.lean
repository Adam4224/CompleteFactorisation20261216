module

public import BitGenusCMProductLaw

@[expose] public section

/-! Finite interpolation sets and complete sets of tests for homogeneous functions. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
variable {X Y Z I J L K : Type} [Field K] {d e n m : ℕ}
variable {U : X → I → K} {V : X → J → K} {W : X → L → K}

def Interp (U : X → I → K) (d : ℕ) (s : Finset X) :=
  ∀ x ∈ s, ∃ f, Rep U d f ∧ f x ≠ 0 ∧ ∀ y ∈ s, f y ≠ 0 → y = x

def Capacity (U : X → I → K) (d n : ℕ) := ∀ s, Interp U d s → s.card ≤ n

def Detects (U : X → I → K) (d : ℕ) (s : Finset X) :=
  ∀ f, Rep U d f → (∀ x ∈ s, f x = 0) → ∀ x, f x = 0

variable {s : Finset X}

theorem Interp.insert (h : Interp U d s) {x : X} {g : X → K} (u : Rep U d g)
    (nz : g x ≠ 0) (z : ∀ y ∈ s, g y = 0) : Interp U d (insert x s) := by
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|t
  · refine ⟨g,u,nz,fun a b c => (Finset.mem_insert.mp b).resolve_right (fun r => c (z _ r))⟩
  obtain ⟨f,r,v,a⟩ := h _ t
  refine ⟨_,r.add (u.scalar (-(f x/g x))),by simpa [z _ t] using v,?_⟩
  intro w hw k
  rcases Finset.mem_insert.mp hw with rfl|l
  · exact False.elim (k (by rw [neg_mul,div_mul_cancel₀ _ nz,add_neg_cancel]))
  apply a _ l
  simpa [z _ l] using k

theorem Capacity.detect (h : Capacity U d n) : ∃ s, s.card ≤ n ∧ Detects U d s := by
  suffices ∀ k : ℕ, ∀ t : Finset X, Interp U d t → n ≤ t.card+k →
      ∃ s : Finset X, s.card ≤ n ∧ Detects U d s from
    this n ∅ (by simp [Interp]) (by simp)
  intro k
  induction k with
  | _ =>
    intro t ht card
    by_cases e : Detects U d t
    · exact ⟨t,h t ht,e⟩
    unfold Detects at e
    push Not at e
    obtain ⟨f,r,z,x,nz⟩ := e
    have a := ht.insert r nz z
    have b := h _ a
    have c := Finset.card_insert_of_notMem (show x ∉ t from fun i => nz (z x i))
    first | omega | rename_i ih; exact ih _ a (by omega)

theorem Interp.independent {Y : Type} [Fintype Y] {t : Y → X}
    {f : Y → X → K} (nz : ∀ i, f i (t i) ≠ 0)
    (z : ∀ i j, f i (t j) ≠ 0 → j = i) : LinearIndependent K f := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have b := congrFun hc (t i)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at b
  rw [Finset.sum_eq_single i] at b
  · exact (mul_eq_zero.mp b).resolve_right (nz i)
  · intro j _ ne
    rw [show f j (t i) = 0 from by_contra fun e => ne (z j i e).symm,mul_zero]
  · simp

theorem Detects.capacity (h : Detects U d s) : Capacity U d s.card := by
  intro t ht
  choose f u a b using fun i : t => ht i.val i.property
  let g := fun i : t => fun x : s => f i x.val
  have li : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have r := Rep.sum Finset.univ (fun i => (u i).scalar (c i))
    have q := h _ r (fun x hx => by
      simpa only [g,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
        using congrFun hc ⟨x,hx⟩)
    exact Fintype.linearIndependent_iff.mp (Interp.independent (t := fun i : t => i.val) a
      (fun i j z => Subtype.ext (b i _ j.property z))) c (by
        ext x; simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using q x)
  simpa using li.fintype_card_le_finrank

theorem Capacity.mono (h : Capacity U d n) (le : n ≤ m) : Capacity U d m :=
  fun _ u => (h _ u).trans le

theorem Interp.pull (h : Interp V d s) (a : Maps U V e) : Interp U (e*d) s := by
  intro x hx
  obtain ⟨f,r,k,t⟩ := h _ hx
  obtain ⟨c,g,u⟩ := a x
  exact ⟨_,Maps.pull u r,mul_ne_zero (pow_ne_zero _ g) k,fun y hy v =>
    t _ hy (right_ne_zero_of_mul v)⟩

theorem Capacity.of_maps (h : Capacity U (e*d) n) (a : Maps U V e) : Capacity V d n :=
  fun s b => h s (b.pull a)

theorem Capacity.of_surj {B : Y → I → K} {f : X → Y}
    (h : Capacity (fun x => B (f x)) d n) (sur : Function.Surjective f) : Capacity B d n := by
  obtain ⟨s,card,t⟩ := h.detect
  refine Detects.capacity (U := B) (d := d) (s := s.image f) ?_ |>.mono
    (Finset.card_image_le.trans card)
  intro g r z y
  obtain ⟨x,rfl⟩ := sur y
  exact t _ (r.pre f) (fun a ha => z _ (Finset.mem_image_of_mem _ ha)) x

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Capacity.of_surj
