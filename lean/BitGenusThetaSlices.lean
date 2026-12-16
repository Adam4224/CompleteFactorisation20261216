module

public import BitGenusThetaSecants

@[expose] public section

/-! A slice of a product of theta translates. One free factor
can impose two independent zeros on a different translate. -/
noncomputable section
namespace BitGenusTheta.Theta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {G K : Type} [AddCommGroup G] [Field K] (T : Theta G)

def axis (a : G) : Set G := {x | x-a ∈ T.S}

theorem axis_zero : T.axis 0 = T.S := by ext; simp [axis]

theorem axis_infinite (a : G) : (T.axis a).Infinite := by
  intro h
  apply T.infinite
  exact (h.image (fun x => x-a)).subset (fun x hx =>
    ⟨x+a,by simpa [axis] using hx,add_sub_cancel_right _ _⟩)

theorem axis_cross {a b : G} (ne : a ≠ b) : (T.axis a ∩ T.axis b).Finite := by
  obtain ⟨x,y,h,_⟩ := T.intersection (b-a) (sub_ne_zero.mpr ne.symm)
  apply ((Set.finite_singleton (y+a)).insert (x+a)).subset
  intro z hz
  have e := (h (z-a)).mp ⟨hz.1,by rw [show z-a-(b-a) = z-b by abel]; exact hz.2⟩
  exact e.imp (sub_eq_iff_eq_add.mp ·) (sub_eq_iff_eq_add.mp ·)

theorem through (x : G) (p : Set G) (hp : p.Finite) :
    ∃ t ∉ p, x ∈ T.axis t := by
  obtain ⟨y,hy,h⟩ := T.infinite.exists_notMem_finite (hp.image (fun v => x-v))
  exact ⟨x-y,fun e => h ⟨_,e,sub_sub_cancel _ _⟩,by simpa [axis] using hy⟩

theorem axis_pair {a x y : G} (hx : x ∈ T.axis a) (hy : y ∈ T.axis a) :
    x ∈ T.axis (x+y-a-T.c) ∧ y ∈ T.axis (x+y-a-T.c) := by
  constructor
  · change x - _ ∈ T.S
    rw [show x - (x+y-a-T.c) = T.c - (y-a) by abel,T.symmetry]
    exact hy
  · change y - _ ∈ T.S
    rw [show y - (x+y-a-T.c) = T.c - (x-a) by abel,T.symmetry]
    exact hx

def cut (V : Submodule K (G → K)) (s : Set G) : Submodule K (G → K) where
  carrier := {f | f ∈ V ∧ ∀ x ∈ s, f x = 0}
  zero_mem' := ⟨V.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun {x y} hx hy => ⟨V.add_mem hx.1 hy.1,fun z hz => by
    rw [Pi.add_apply,hx.2 z hz,hy.2 z hz,add_zero]⟩
  smul_mem' := fun c _ h => ⟨V.smul_mem c h.1,fun z hz => by rw [Pi.smul_apply,h.2 z hz,smul_zero]⟩

omit [AddCommGroup G] in
theorem cut_le (V : Submodule K (G → K)) (s : Set G) : cut V s ≤ V := fun _ h => h.1

omit [AddCommGroup G] in
instance cut_fin (V : Submodule K (G → K)) [Module.Finite K V] (s : Set G) :
    Module.Finite K (cut V s) := Submodule.finiteDimensional_of_le (cut_le V s)

omit [AddCommGroup G] in
theorem cut_lt {V : Submodule K (G → K)} {s : Set G} {f : G → K} {x : G}
    (hf : f ∈ V) (hx : x ∈ s) (ne : f x ≠ 0) : cut V s < V :=
  lt_of_le_not_ge (cut_le _ _) (fun h => ne ((h hf).2 x hx))

theorem peel_two (V : Submodule K (G → K)) [Module.Finite K V] (t : G)
    (B : Set G) (fin : B.Finite)
    (forms : ∀ a ∉ B, ∃ f ∈ cut V (T.axis a), {x ∈ T.axis t | f x = 0}.Finite) :
    ∃ a ∉ B, finrank K (cut V (T.axis t ∩ T.axis a)) + 2 ≤ finrank K V := by
  let : Infinite T.S := T.infinite.to_subtype
  let : Infinite G := Infinite.of_injective
    (fun z : T.S => z.val) Subtype.val_injective
  obtain ⟨v,_,hv⟩ := Set.infinite_univ.exists_notMem_finite fin
  obtain ⟨f,hf,h⟩ := forms v hv
  obtain ⟨x,hx,nx⟩ := (T.axis_infinite t).exists_notMem_finite h
  have l := Submodule.finrank_lt_finrank_of_lt (cut_lt hf.1 (Set.mem_singleton x)
    (fun e => nx ⟨hx,e⟩))
  obtain ⟨b,hb,xb⟩ := T.through x B fin
  obtain ⟨g,hg,k⟩ := forms b hb
  let bad := fun a => a + T.c + t - x
  obtain ⟨y,hy,ny⟩ := (T.axis_infinite t).exists_notMem_finite (k.union (fin.image bad))
  let a := x+y-t-T.c
  have ha : a ∉ B := fun e => ny (.inr ⟨a,e,by unfold bad a; abel⟩)
  obtain ⟨xa,ya⟩ := T.axis_pair hx hy
  have lt : cut V (T.axis t ∩ T.axis a) < cut V {x} := by
    refine lt_of_le_not_ge (fun w hw => ⟨hw.1,?_⟩) ?_
    · exact fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hw.2 x ⟨hx,xa⟩
    · intro sub
      have g0 : g ∈ cut V {x} := ⟨hg.1,by simpa using hg.2 x xb⟩
      exact ny (.inl ⟨hy,(sub g0).2 y ⟨hy,ya⟩⟩)
  have r := Submodule.finrank_lt_finrank_of_lt lt
  exact ⟨a,ha,by omega⟩

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.peel_two
