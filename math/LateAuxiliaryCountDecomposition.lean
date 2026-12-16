module

public import LateAuxiliaryOriginalResidual
public import PhysicalLateAuxiliaryProxyFluctuation

@[expose] public section

/-! Astra 6.2. Word-by-word identity for the actually observed late
auxiliary count, including early factors and exhausted coefficient tapes. -/
noncomputable section
namespace LateAuxiliaryCountDecomposition
open Finset FifthIncoming IntegerInputScales
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open PhysicalPointTest AuxiliaryCompletedLaw
open PhysicalLateAuxiliaryScalarTypical (proxy)
open scoped Classical BigOperators

def hits {j N n q : ℕ} {r : Row} (p Q a : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (o : Request (exponent j r N)) (z : Fin (n+2)→ℤ) : ℝ :=
  if Q∣N then 0 else ∑v∈LateAuxiliaryPhysicalCentre.points (j:=j) (r:=r) (N:=N) q p Q a s,
    (test o).read (FifthChildPointCase.value q Q a f v z)

theorem completed {j N n q : ℕ} {r : Row} (p Q a : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (o : Request (exponent j r N)) (z : Option (Fin (n+2)→ℤ)) :
    observed (hits p Q a s f o) z=
      PhysicalLateAuxiliaryProxyFluctuation.observable p Q a s f o z+
        observed (LateAuxiliaryResidualSquare.guardedCount p Q a s f o) z := by
  cases z with
  | none =>
    change 0=PhysicalLateAuxiliaryProxyFluctuation.observable p Q a s f o none+0
    unfold PhysicalLateAuxiliaryProxyFluctuation.observable
    split <;> simp [observed]
  | some z =>
    change hits p Q a s f o z=PhysicalLateAuxiliaryProxyFluctuation.observable p Q a s f o (some z)+
      LateAuxiliaryResidualSquare.guardedCount p Q a s f o z
    unfold hits PhysicalLateAuxiliaryProxyFluctuation.observable LateAuxiliaryResidualSquare.guardedCount
    by_cases branch : Q∣N
    · simp only [if_pos branch,add_zero]
    · simp only [if_neg branch,observed,Option.elim_some,←sum_add_distrib]
      apply sum_congr rfl
      intro v _hv
      unfold proxy LateAuxiliaryResidualSites.observable
      dsimp only
      ring

theorem word {j N n q : ℕ} {r : Row} (p Q a : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (o : Request (exponent j r N)) (xs : List (Option ℤ)) :
    let z := PhysicalFiniteSampler.decode (n+2) xs
    hits p Q a s f o z=
      PhysicalLateAuxiliaryProxyFluctuation.observable p Q a s f o (some z)+
        LateAuxiliaryResidualSquare.guardedCount p Q a s f o z :=
  completed p Q a s f o (some (PhysicalFiniteSampler.decode (n+2) xs))

end LateAuxiliaryCountDecomposition
#print axioms LateAuxiliaryCountDecomposition.completed
#print axioms LateAuxiliaryCountDecomposition.word
