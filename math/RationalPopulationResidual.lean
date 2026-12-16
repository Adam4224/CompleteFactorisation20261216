module

public import RationalPointInverse

@[expose] public section

/-! Astra 6.2. A signed two-sided residual for the actual unrejected
point count, evaluated at the public offset and marked root. -/
noncomputable section
namespace RationalPopulationResidual
open Finset RationalPointInverse PhysicalRationalHistogram OriginalRational RationalSampling
open scoped Classical

theorem scalar {R : Type*} [CommRing R] (e w t v b : R) (inv : w*e=1) :
    v=t*w*b ↔ e*v=t*b := by
  constructor
  · intro h;linear_combination e*h+t*b*inv
  · intro h;linear_combination w*h-v*inv

theorem decode {Q q r e v b : ℕ} (s : ZMod q) (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ)
    (u : (ZMod Q)ˣ×(ZMod q)ˣ) (iq : (wQ:ZMod Q)*e=1) (il : (wq:ZMod q)*e=1)
    (uv : v.Coprime Q ∧ v.Coprime q) (ub : b.Coprime Q ∧ b.Coprime q)
    (ue : code Q q wQ wq (r,s)=embed Q q u) :
    ratio Q q (v,b)=u ↔ (e:ZMod Q)*v=(r:ZMod Q)*b ∧ (e:ZMod q)*v=((r:ZMod q)-(Q:ZMod q)*s)*b := by
  have f := congrArg Prod.fst ue;have g := congrArg Prod.snd ue
  change (r:ZMod Q)*(wQ:ZMod Q)=(u.1:ZMod Q) at f
  change ((r:ZMod q)-(Q:ZMod q)*s)*(wq:ZMod q)=(u.2:ZMod q) at g
  have left : unit Q v=u.1*unit Q b ↔ (e:ZMod Q)*v=(r:ZMod Q)*b := by
    rw [←(scalar (e:ZMod Q) (wQ:ZMod Q) r v b iq),f,←unitVal uv.1,←unitVal ub.1]
    exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  have right : unit q v=u.2*unit q b ↔ (e:ZMod q)*v=((r:ZMod q)-(Q:ZMod q)*s)*b := by
    rw [←(scalar (e:ZMod q) (wq:ZMod q) ((r:ZMod q)-(Q:ZMod q)*s) v b il),g,←unitVal uv.2,←unitVal ub.2]
    exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  change coords Q q v/coords Q q b=u ↔ _
  rw [div_eq_iff_eq_mul,←left,←right,Prod.ext_iff]
  rfl

theorem signedCount (q Q r e cap : ℕ) [NeZero Q] [NeZero q] (s : ZMod q) (V B : Finset ℕ)
    (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ) (u : (ZMod Q)ˣ×(ZMod q)ˣ)
    (ep : 0<e) (qc : Q.Coprime q) (bmax : ∀b∈B,b≤cap) (geo : ∀v∈V,∀b∈B,e*v≤r*b)
    (iq : (wQ:ZMod Q)*e=1) (il : (wq:ZMod q)*e=1)
    (vc : ∀v∈V,v.Coprime Q ∧ v.Coprime q) (bc : ∀b∈B,b.Coprime Q ∧ b.Coprime q)
    (ue : code Q q wQ wq (r,s)=embed Q q u) :
    (((raw q Q r e cap s V B).card:ℝ)-marginal Q q V B u)^2=sampleCost Q q V B wQ wq (r,s) := by
  have sets : window q Q r e s V B=(V ×ˢ B).filter (fun z => ratio Q q z=u) := by
    ext z
    simp only [window,mem_filter]
    apply and_congr_right;intro h
    exact (decode s wQ wq u iq il (vc _ (mem_product.mp h).1) (bc _ (mem_product.mp h).2) ue).symm
  have pop : ((raw q Q r e cap s V B).card:ℝ)=RationalProjection.hist (V ×ˢ B) (ratio Q q) u := by
    rw [exactCount q Q r e cap s V B (NeZero.pos Q) ep qc bmax geo,sets,RationalProjection.hist,←sum_filter]
    simp
  rw [pop,atUnit Q q V B wQ wq (r,s) u ue]
  rfl

end RationalPopulationResidual
#print axioms RationalPopulationResidual.signedCount
