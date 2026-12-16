module

public import BitGenusThetaSlices

@[expose] public section

/-! Nine independent quartets vanish on the chosen theta divisor.
Restriction thus costs at least nine of the sixteen dimensions. -/
noncomputable section
namespace BitGenusTheta.Theta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {G K : Type} [AddCommGroup G] [Field K] (T : Theta G)

def Quartets (W : Submodule K (G → K)) := ∀ a b c d, a+b+c+d = (0:G) →
  ∃ f ∈ W, ∀ z, f z = 0 ↔ z ∈ T.axis a ∨ z ∈ T.axis b ∨ z ∈ T.axis c ∨ z ∈ T.axis d

theorem avoid_four {a b c d t : G} {f : G → K}
    (h : ∀ z, f z = 0 ↔ z ∈ T.axis a ∨ z ∈ T.axis b ∨ z ∈ T.axis c ∨ z ∈ T.axis d)
    (ha : t ≠ a) (hb : t ≠ b) (hc : t ≠ c) (hd : t ≠ d) :
    {x ∈ T.axis t | f x = 0}.Finite := by
  apply ((T.axis_cross ha).union ((T.axis_cross hb).union
    ((T.axis_cross hc).union (T.axis_cross hd)))).subset
  rintro x ⟨hx,hz⟩
  rcases (h x).mp hz with e|e|e|e
  · exact .inl ⟨hx,e⟩
  · exact .inr (.inl ⟨hx,e⟩)
  · exact .inr (.inr (.inl ⟨hx,e⟩))
  · exact .inr (.inr (.inr ⟨hx,e⟩))

theorem subtract_three (V : Submodule K (G → K)) [Module.Finite K V]
    (a b t : G) (ha : t ≠ a) (hb : t ≠ b)
    (prod : ∀ c d, a+b+c+d = (0:G) → ∃ f ∈ V, ∀ z, f z = 0 ↔
      z ∈ T.axis a ∨ z ∈ T.axis b ∨ z ∈ T.axis c ∨ z ∈ T.axis d) :
    finrank K (cut V (T.axis t)) + 3 ≤ finrank K V := by
  let B : Set G := {t,-(a+b+t)}
  have forms (c) (e : c ∉ B) : ∃ f ∈ cut V (T.axis c), {x ∈ T.axis t | f x = 0}.Finite := by
    obtain ⟨f,hf,h⟩ := prod c (-(a+b+c)) (add_neg_cancel _)
    have hc : t ≠ c := fun eq => e (.inl eq.symm)
    have hd : t ≠ -(a+b+c) := fun eq => e (.inr (Set.mem_singleton_iff.mpr (by rw [eq];abel)))
    exact ⟨f,⟨hf,fun z hz => (h z).mpr (.inr (.inr (.inl hz)))⟩,T.avoid_four h ha hb hc hd⟩
  obtain ⟨c,hc,le⟩ := T.peel_two V t B (by simp [B]) forms
  obtain ⟨f,hf,h⟩ := forms c hc
  obtain ⟨x,hx,nx⟩ := (T.axis_infinite t).exists_notMem_finite h
  have lt : cut V (T.axis t) < cut V (T.axis t ∩ T.axis c) := by
    refine lt_of_le_not_ge (fun g hg => ⟨hg.1,fun z hz => hg.2 z hz.1⟩) ?_
    intro k
    exact nx ⟨hx,(k (show f ∈ cut V (T.axis t ∩ T.axis c) from
      ⟨hf.1,fun z hz => hf.2 z hz.2⟩)).2 x hx⟩
  have r := Submodule.finrank_lt_finrank_of_lt lt
  omega

theorem subtract_five (W : Submodule K (G → K)) [Module.Finite K W] (prod : T.Quartets W)
    (a t : G) (ha : t ≠ a) :
    finrank K (cut (cut W (T.axis a)) (T.axis t)) + 5 ≤ finrank K (cut W (T.axis a)) := by
  let V := cut W (T.axis a)
  have forms (b) (e : b ∉ ({t} : Set G)) :
      ∃ f ∈ cut V (T.axis b), {x ∈ T.axis t | f x = 0}.Finite := by
    obtain ⟨c,_,hc⟩ := T.infinite.exists_notMem_finite
      (show ({t,-(a+b+t)} : Set G).Finite by simp)
    obtain ⟨f,hf,h⟩ := prod a b c (-(a+b+c)) (add_neg_cancel _)
    have hb : t ≠ b := fun eq => e eq.symm
    have ct : t ≠ c := fun eq => hc (.inl eq.symm)
    have hd : t ≠ -(a+b+c) := fun eq => hc (.inr (Set.mem_singleton_iff.mpr (by rw [eq];abel)))
    exact ⟨f,⟨⟨hf,fun z hz => (h z).mpr (.inl hz)⟩,fun z hz => (h z).mpr (.inr (.inl hz))⟩,
      T.avoid_four h ha hb ct hd⟩
  obtain ⟨b,hb,le⟩ := T.peel_two V t {t} (Set.finite_singleton _) forms
  let U := cut V (T.axis t ∩ T.axis b)
  have lt := T.subtract_three U a b t ha (fun e => hb e.symm) (by
    intro c d e
    obtain ⟨f,hf,h⟩ := prod a b c d e
    exact ⟨f,⟨⟨hf,fun z hz => (h z).mpr (.inl hz)⟩,
      fun z hz => (h z).mpr (.inr (.inl hz.2))⟩,h⟩)
  have eq : cut U (T.axis t) = cut V (T.axis t) := by
    exact le_antisymm (fun f hf => ⟨hf.1.1,hf.2⟩) (fun f hf =>
      ⟨⟨hf.1,fun z hz => hf.2 z hz.1⟩,hf.2⟩)
  rw [eq] at lt
  exact (Nat.add_le_add_right lt 2).trans le

theorem nine (W : Submodule K (G → K)) [Module.Finite K W] (prod : T.Quartets W) :
    9 ≤ finrank K (cut W T.S) := by
  obtain ⟨t,_,ht⟩ := T.infinite.exists_notMem_finite (Set.finite_singleton (0:G))
  obtain ⟨u,_,hu⟩ := T.infinite.exists_notMem_finite
    (show ({0,t} : Set G).Finite by simp)
  let V := cut (cut W (T.axis 0)) (T.axis t)
  have five := T.subtract_five W prod 0 t ht
  have three := T.subtract_three V 0 t u (fun e => hu (.inl e)) (fun e => hu (.inr e)) (by
    intro c d e
    obtain ⟨f,hf,h⟩ := prod 0 t c d e
    exact ⟨f,⟨⟨hf,fun z hz => (h z).mpr (.inl hz)⟩,
      fun z hz => (h z).mpr (.inr (.inl hz))⟩,h⟩)
  let v := -(0+t+u)
  obtain ⟨f,hf,h⟩ := prod 0 t u v (add_neg_cancel _)
  have mem : f ∈ cut V (T.axis u) :=
    ⟨⟨⟨hf,fun z hz => (h z).mpr (.inl hz)⟩,fun z hz => (h z).mpr (.inr (.inl hz))⟩,
      fun z hz => (h z).mpr (.inr (.inr (.inl hz)))⟩
  obtain ⟨w,_,hw⟩ := T.infinite.exists_notMem_finite
    (show ({0,t,u,v} : Set G).Finite by simp)
  have k := T.avoid_four h (t := w) (fun e => hw (.inl e)) (fun e => hw (.inr (.inl e)))
    (fun e => hw (.inr (.inr (.inl e)))) (fun e => hw (.inr (.inr (.inr e))))
  obtain ⟨x,hx,nx⟩ := (T.axis_infinite w).exists_notMem_finite k
  have one := Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨f,mem,fun e => nx ⟨hx,congrFun e x⟩⟩)
  rw [← T.axis_zero]
  exact (Nat.add_le_add_right ((Nat.add_le_add_right one 3).trans three) 5).trans five

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.nine
