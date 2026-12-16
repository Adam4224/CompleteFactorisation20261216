module

public import BitGenusCMGraphGrowth
public import BitGenusCMGridScalar

@[expose] public section

/-! Algebraicity and the five maps on the common product of coordinates. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
open Projective
open LPPIntegralClass LPPQuarticRealSubfield

theorem local_maps {X : Type} {f g : X → ProjectiveSurface D J}
    (h : Rect.Local (frame D J).model f g) : ∃ n, Maps
      (fun x => (frame D J).model.vec (f x)) (fun x => (frame D J).model.vec (g x)) n := by
  obtain ⟨d,t⟩ := h
  refine ⟨d,fun x => ?_⟩
  obtain ⟨P,r,c,n,e⟩ := t x
  exact ⟨c,n,fun i => ⟨_,r i,fun y => (congrFun (e y) i).symm⟩⟩

theorem coords_neg : ∃ m, Maps (coords D J) (fun y => coords D J (-y)) m := by
  unfold coords
  simp only [map_neg]
  exact local_maps D J ((Rect.identity (embed D J)).neg (frame D J).regular)

theorem coords_F (k : ℕ) :
    ∃ m, Maps (coords D J) (fun y => coords D J ((F J)^[k] y)) m := by
  let L := lift D J
  have h := (Rect.identity (D := (frame D J).model) (embed D J)).power
    (L.power.iter k) (L.power.iter_form L.homogeneous k)
  have e (y : A J) : (L.power.iter k).hom (embed D J y) = embed D J ((F J)^[k] y) := by
    rw [L.power.iter_hom];exact Fr_iter D J y k
  simp only [e] at h
  exact local_maps D J h

variable {I : Pairs p a b} {c : LPPIntegralClass.CM p a b}
variable {J} (h : Sends I J c) (α : A I →+ A J)

def joined := tensor (tensor (coords D I) (fun x => coords D J (h.induced x)))
  (fun x => coords D J (α x))

theorem join_law : Law (joined D h α) :=
  ((coords_law D I).product ((coords_law D J).comp h.induced)).product
    ((coords_law D J).comp α)

include ord in
theorem join_sep : Separates (joined D h α) := by
  have s : Separates (coords D I) := coords_sep D I ord
  have p := (coords_law D J)
  have l := Maps.left (coords D I) (V := fun x => coords D J (h.induced x))
    (fun _ => p.ne _)
  have r := Maps.left (tensor (coords D I) (fun x => coords D J (h.induced x)))
    (V := fun x => coords D J (α x)) (fun _ => p.ne _)
  exact s.pull id Function.injective_id (r.trans l)

theorem join_maps (i : Fin 5) :
    AlgebraicMap (joined D h α) (coords D J) (h.family α i) := by
  let U := coords D I
  let V := fun x => coords D J (h.induced x)
  let W := fun x => coords D J (α x)
  have l := (coords_law D I)
  have r := (coords_law D J)
  cases i using Fin.cases with
  | zero =>
    rw [Sends.family,Fin.cons_zero]
    exact ⟨1,Maps.right (U := tensor U V) (fun x => tensor_ne (l.ne x) (r.ne _)) W⟩
  | succ j =>
    rw [Sends.family,Fin.cons_succ]
    have e (x) : ((Sends.root J j.val).comp h).induced x = (F J)^[j.val] (h.induced x) := by
      apply Subtype.ext
      rw [iterate_val]
      change ((Sends.root J j.val).comp h).quotient x.val = (ambientF J ^ j.val) (h.quotient x.val)
      obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) x.val
      rw [← show residue I z = _ from hz,Sends.value,Sends.value,pow_residue,mul_assoc]
    have v : Maps (joined D h α) V 1 :=
      (Maps.left (tensor U V) (V := W) (fun _ => r.ne _)).trans (Maps.right l.ne V)
    obtain ⟨m,t⟩ := coords_F D J j.val
    unfold AlgebraicMap
    simp only [e]
    exact ⟨_,v.trans (t.pre h.induced)⟩

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.join_maps
