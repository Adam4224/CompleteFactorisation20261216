module

public import BitGenusCMGraphRestriction
public import BitGenusCMEvaluation

@[expose] public section

/-! Work with all compatible rational representatives simultaneously.
The common projection need not admit an additive section. -/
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
variable {J} {I : Pairs p a b} (α : A J ≃+ A I)

def joint : AddSubgroup (A J × Q (surface D J) × Q (surface D I)) where
  carrier := {x | (surface D J).proj x.2.1.val = points D.choice J x.1 ∧
    (surface D I).proj x.2.2.val = points D.choice I (α x.1)}
  zero_mem' := by
    change (surface D J).proj 0 = points D.choice J 0 ∧
      (surface D I).proj 0 = points D.choice I (α 0)
    simp
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    change (surface D J).proj (x.2.1.val+y.2.1.val) = points D.choice J (x.1+y.1) ∧
      (surface D I).proj (x.2.2.val+y.2.2.val) = points D.choice I (α (x.1+y.1))
    simp only [map_add,a,b,c,d,and_self]
  neg_mem' := by
    rintro x ⟨a,b⟩
    change (surface D J).proj (-x.2.1.val) = points D.choice J (-x.1) ∧
      (surface D I).proj (-x.2.2.val) = points D.choice I (α (-x.1))
    simp only [map_neg,a,b,and_self]

def basePt : joint D α →+ A J := ⟨⟨fun x => x.val.1,rfl⟩,fun _ _ => rfl⟩
def firstPt : joint D α →+ Q (surface D J) := ⟨⟨fun x => x.val.2.1,rfl⟩,fun _ _ => rfl⟩
def otherPt : joint D α →+ Q (surface D I) := ⟨⟨fun x => x.val.2.2,rfl⟩,fun _ _ => rfl⟩

theorem joint_surj : Function.Surjective (basePt D α) := by
  intro x
  exact ⟨⟨(x,representative D J x,representative D I (α x)),rep_proj D J _,rep_proj D I _⟩,rfl⟩

theorem first_eval :
    Nonempty ((thetaSet D J ord reg).Evaluation (basePt D α) (spaceFour D J ord reg)
      (sampleTheta D J (firstPt D α) (representative D J (offset D J ord)))) := by
  refine evaluation D J ord reg _ _ _ (basePt D α) id ?_ (fun _ => Iff.rfl)
    (fun _ _ h => h) ⟨fun _ => 1,fun _ => one_ne_zero,fun f m => ⟨f,m,fun _ => (one_mul _).symm⟩⟩
  intro x
  exact (map_add (surface D J).proj (firstPt D α x).val _).trans
    ((congrArg₂ (· + ·) x.property.1 (rep_proj D J _)).trans (map_add _ _ _).symm)

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.first_eval
