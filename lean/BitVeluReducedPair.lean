module

public import EllipticShortFunctionField
public import Batteries.Tactic.OpenPrivate
import all EllipticShortFunctionField

@[expose] public section

/-! Astra 6.2. A function on the actual short target curve has a single
polynomial denominator reduced simultaneously against both numerators.
This is the representation used to rule out finite poles of a chord norm. -/
noncomputable section
namespace BitVeluReducedPair
open Polynomial EllipticShortFunctionField EllipticFrobeniusDegree
open private polyInjective from EllipticShortFunctionField
open scoped Classical Polynomial
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000

variable {K : Type*} [Field K] (A B : K)

structure Representation (z : F A B) where
  P : K[X]
  Q : K[X]
  D : K[X]
  nonzero : D≠0
  equation : polyMap A B D*z=polyMap A B P+yField (W A B)*polyMap A B Q

private theorem cleared (r : RatFunc K) :
    polyMap A B r.denom*embed A B r=polyMap A B r.num := by
  let i := algebraMap K[X] (RatFunc K)
  have eq : i r.denom*r=i r.num := by
    calc
      _ = i r.denom*(i r.num/i r.denom) :=
        congrArg (fun x=>i r.denom*x) (RatFunc.num_div_denom r).symm
      _ = _ := by rw [mul_comm,div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero r.denom_ne_zero)]
  simpa only [i,map_mul,embed_polynomial] using congrArg (embed A B) eq

private theorem exists_pair (z : F A B) : Nonempty (Representation A B z) := by
  obtain ⟨r,s,eq⟩ := rational_pair A B z
  refine ⟨⟨r.num*s.denom,s.num*r.denom,r.denom*s.denom,
    mul_ne_zero r.denom_ne_zero s.denom_ne_zero,?_⟩⟩
  rw [eq,map_mul,map_mul,map_mul]
  calc
    _ = (polyMap A B r.denom*embed A B r)*polyMap A B s.denom+
        yField (W A B)*((polyMap A B s.denom*embed A B s)*polyMap A B r.denom) := by ring
    _ = _ := by rw [cleared A B r,cleared A B s]

theorem reduced_pair (z : F A B) :
    ∃ R : Representation A B z, ∀ u,R.D.eval u=0 → ¬(R.P.eval u=0 ∧ R.Q.eval u=0) := by
  let candidate (n : ℕ) := ∃ R : Representation A B z,R.D.natDegree=n
  have E : ∃ n,candidate n := by
    obtain ⟨R⟩ := exists_pair A B z
    exact ⟨R.D.natDegree,R,rfl⟩
  obtain ⟨R,minimal⟩ := Nat.find_spec E
  refine ⟨R,?_⟩
  intro u du both
  obtain ⟨p,pe⟩ := dvd_iff_isRoot.mpr both.1
  obtain ⟨q,qe⟩ := dvd_iff_isRoot.mpr both.2
  obtain ⟨d,de⟩ := dvd_iff_isRoot.mpr du
  have d0 : d≠0 := fun h=>R.nonzero (by simp only [de,h,mul_zero])
  have lin : (X-C u:K[X])≠0 := X_sub_C_ne_zero u
  have fieldLin : polyMap A B (X-C u)≠0 := fun e=>lin (polyInjective A B (e.trans (map_zero _).symm))
  have relation : polyMap A B d*z=polyMap A B p+yField (W A B)*polyMap A B q := by
    have eq := R.equation
    rw [pe,qe,de,map_mul,map_mul,map_mul] at eq
    apply mul_left_cancel₀ fieldLin
    linear_combination eq
  have degree : R.D.natDegree=d.natDegree+1 := by
    rw [de,natDegree_mul lin d0,natDegree_X_sub_C]
    omega
  have lower := Nat.find_min' E (show candidate d.natDegree from ⟨⟨p,q,d,d0,relation⟩,rfl⟩)
  omega

end BitVeluReducedPair

set_option linter.hashCommand false in
#print axioms BitVeluReducedPair.reduced_pair
