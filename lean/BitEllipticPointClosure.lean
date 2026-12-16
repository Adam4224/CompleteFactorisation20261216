module

public import BitEllipticConstantPoints
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! Astra 6.2. Recover relative-field point maps from their geometric
maps on closures when point coordinates descend. Extension of
coefficient embeddings to closures gives exact compatibility and
makes the descended maps independent of choices. -/
noncomputable section
namespace BitEllipticPointClosure
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent EllipticVeluScalarExtension
open BitEllipticConstantPoints
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L]
variable {a b c d : ZMod p}

abbrev close (L : Type*) [Field L] [Algebra (ZMod p) L] :
    L→ₐ[ZMod p]AlgebraicClosure L := ringInclusion

theorem map_comp {M : Type*} [Field M] [Algebra (ZMod p) M]
    (f : K→ₐ[ZMod p]L) (g : L→ₐ[ZMod p]M) (P : Points K a b) :
    pointMap (g.comp f) P=pointMap g (pointMap f P) := by
  cases P <;> rfl

theorem extend (f : K→ₐ[ZMod p]L) :
    ∃ g : AlgebraicClosure K→ₐ[ZMod p]AlgebraicClosure L,
      g.comp (close K)=(close L).comp f :=
  IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := AlgebraicClosure K) ((close L).comp f)

variable (u : Points (AlgebraicClosure L) a b→+Points (AlgebraicClosure L) c d)
variable (lies : ∀ P : Points L a b,∃ Q : Points L c d,pointMap (close L) Q=u (pointMap (close L) P))

def descend : Points L a b→+Points L c d where
  toFun P := Classical.choose (lies P)
  map_zero' := by
    apply BitEllipticGenericDegree.pointMap_injective (a:=c) (b:=d) (close L)
    rw [Classical.choose_spec (lies 0),map_zero,map_zero]
    exact (map_zero _).symm
  map_add' P Q := by
    apply BitEllipticGenericDegree.pointMap_injective (a:=c) (b:=d) (close L)
    rw [Classical.choose_spec (lies (P+Q)),map_add,map_add,map_add,
      Classical.choose_spec (lies P),Classical.choose_spec (lies Q)]

theorem reads_back (P : Points L a b) :
    pointMap (close L) (descend u lies P)=u (pointMap (close L) P) :=
  Classical.choose_spec (lies P)

variable (v : Points (AlgebraicClosure K) a b→+Points (AlgebraicClosure K) c d)
variable (stays : ∀ P : Points K a b, ∃ Q : Points K c d,pointMap (close K) Q=v (pointMap (close K) P))

theorem natural (f : K→ₐ[ZMod p]L) (P : Points K a b)
    (compat : ∀ g : AlgebraicClosure K→ₐ[ZMod p]AlgebraicClosure L,
      g.comp (close K)=(close L).comp f→∀ R : Points (AlgebraicClosure K) a b,
        pointMap g (v R)=u (pointMap g R)) :
    pointMap f (descend v stays P)=descend u lies (pointMap f P) := by
  obtain ⟨g,h⟩ := extend f
  have square {s t : ZMod p} (R : Points K s t) :
      pointMap (close L) (pointMap f R)=pointMap g (pointMap (close K) R) := by
    rw [←map_comp,←map_comp,h]
  apply BitEllipticGenericDegree.pointMap_injective (a:=c) (b:=d) (close L)
  rw [square,reads_back,compat g h,←square,reads_back]

end BitEllipticPointClosure

set_option linter.hashCommand false in
#print axioms BitEllipticPointClosure.natural
