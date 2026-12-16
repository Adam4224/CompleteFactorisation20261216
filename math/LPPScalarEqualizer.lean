module

public import LPPReducedEvaluation
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

@[expose] public section

/-! Astra 6.2. Extension of the prime field preserves the equalizer of two
subalgebra inclusions, even when their difference misses part of the ambient algebra. -/
noncomputable section
namespace LPPScalarEqualizer
open scoped TensorProduct
variable {k F D B C A : Type*} [Field k] [Field F] [Algebra k F]
  [AddCommGroup D] [AddCommGroup B] [AddCommGroup C] [AddCommGroup A]
  [Module k D] [Module k B] [Module k C] [Module k A]

theorem injective (f : B→ₗ[k] A) (inj : Function.Injective f) :
    Function.Injective (f.baseChange F) := by
  obtain ⟨g,h⟩:=f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have e:=congrArg (LinearMap.baseChange F) h
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_id] at e
  exact (show Function.LeftInverse (g.baseChange F) (f.baseChange F) from fun x=>LinearMap.congr_fun e x).injective

theorem scalarExact (f : D→ₗ[k] B) (g : B→ₗ[k] A) (h : Function.Exact f g) :
    Function.Exact (f.baseChange F) (g.baseChange F) := by
  let t:=g.rangeRestrict
  let i:=(LinearMap.range g).subtype
  have restricted : Function.Exact f t := by
    intro x
    exact (show t x=0 ↔ g x=0 from ⟨fun z=>congrArg Subtype.val z,fun z=>Subtype.ext z⟩).trans (h x)
  have hr:=lTensor_exact F restricted (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict g))
  have it:=injective (F:=F) i (fun _ _ h=>Subtype.ext h)
  have eq : g.baseChange F = (i.baseChange F).comp (t.baseChange F) := by
    rw [←LinearMap.baseChange_comp];rfl
  intro x
  rw [eq,LinearMap.comp_apply,←map_zero (i.baseChange F),it.eq_iff]
  exact hr x

theorem pair (left : B→ₗ[k] A) (right : C→ₗ[k] A) (b : D→ₗ[k] B) (c : D→ₗ[k] C)
    (square : ∀ x y,left x=right y ↔ ∃ z,b z=x ∧ c z=y)
    (x : F⊗[k]B) (y : F⊗[k]C) (equal : left.baseChange F x=right.baseChange F y) :
    ∃ z : F⊗[k]D,b.baseChange F z=x ∧ c.baseChange F z=y := by
  let u:=LinearMap.inl k B C
  let v:=LinearMap.inr k B C
  let p:=LinearMap.fst k B C
  let s:=LinearMap.snd k B C
  let h:=b.prod c
  let g:=left.comp p-right.comp s
  have hbase : Function.Exact h g := by
    rintro ⟨x,y⟩
    change left x-right y=0 ↔ ∃ z,(b z,c z)=(x,y)
    rw [sub_eq_zero,square];simp only [Prod.mk.injEq]
  let w:=u.baseChange F x+v.baseChange F y
  have project (d : B×C→ₗ[k] B) (i : B→ₗ[k] B×C) (j : C→ₗ[k] B×C)
      (di : d.comp i=LinearMap.id) (dj : d.comp j=0) :
      d.baseChange F (i.baseChange F x+j.baseChange F y)=x := by
    rw [map_add,←LinearMap.comp_apply,←LinearMap.baseChange_comp,di,LinearMap.baseChange_id,
      LinearMap.id_apply,←LinearMap.comp_apply,←LinearMap.baseChange_comp,dj,LinearMap.baseChange_zero,
      LinearMap.zero_apply,add_zero]
  have projP : p.baseChange F w=x := project p u v rfl rfl
  have projS : s.baseChange F w=y := by
    dsimp only [w]
    rw [map_add,←LinearMap.comp_apply,←LinearMap.baseChange_comp,show s.comp u=0 from rfl,
      LinearMap.baseChange_zero,LinearMap.zero_apply,zero_add,←LinearMap.comp_apply,
      ←LinearMap.baseChange_comp,show s.comp v=LinearMap.id from rfl,LinearMap.baseChange_id,LinearMap.id_apply]
  have gz : g.baseChange F w=0 := by
    change (left.comp p-right.comp s).baseChange F w=0
    rw [LinearMap.baseChange_sub,LinearMap.sub_apply,LinearMap.baseChange_comp,LinearMap.baseChange_comp,
      LinearMap.comp_apply,LinearMap.comp_apply,projP,projS,sub_eq_zero]
    exact equal
  obtain ⟨z,hz⟩:=((scalarExact (F:=F) h g hbase) w).mp gz
  refine ⟨z,?_,?_⟩
  · rw [←projP,←hz,←LinearMap.comp_apply,←LinearMap.baseChange_comp];rfl
  · rw [←projS,←hz,←LinearMap.comp_apply,←LinearMap.baseChange_comp];rfl

end LPPScalarEqualizer
set_option linter.hashCommand false in
#print axioms LPPScalarEqualizer.pair
