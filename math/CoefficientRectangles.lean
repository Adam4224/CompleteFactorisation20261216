module

public import CoefficientPhaseLattice
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! Astra 6.2. The conditioned support as exactly |det/q| disjoint
Cartesian progressions. Both physical divided coordinates have positive
period after choosing the orientation of the two integer indices. -/
noncomputable section
namespace CoefficientRectangles
open CoefficientPhaseLattice BinaryCoefficientLaw EvaluationPlane
open scoped Classical

def orientation (k : ℤ) : ℤ := if k<0 then -1 else 1

theorem orient (k : ℤ) (kn : k≠0) :
    orientation k*orientation k=1 ∧ k*orientation k=(k.natAbs:ℤ) := by
  rw [Int.natCast_natAbs]
  rcases lt_or_gt_of_ne kn with neg|pos
  · simp [orientation,neg,abs_of_neg neg]
  · simp [orientation,not_lt.mpr pos.le,abs_of_pos pos]

def index (s k : ℤ) (p : Fin k.natAbs × (ℤ×ℤ)) : ℤ×ℤ :=
  ((p.1.val:ℤ)-(k.natAbs:ℤ)*p.2.1,orientation k*(s*p.2.1-p.2.2))

theorem indexBijective (s k : ℤ) (kn : k≠0) : Function.Bijective (index s k) := by
  have Kp : 0<k.natAbs := Int.natAbs_pos.mpr kn
  letI : NeZero k.natAbs := ⟨Kp.ne'⟩
  let E := Int.divModEquiv k.natAbs
  have first (t : Fin k.natAbs) (m : ℤ) : E ((t.val:ℤ)-(k.natAbs:ℤ)*m)=(-m,t) := by
    rw [←E.apply_symm_apply (-m,t)]
    congr 1
    change _= -m*(k.natAbs:ℤ)+(t.val:ℤ)
    ring
  have oz := (orient k kn).1
  have orientNZ : orientation k≠0 := fun h => by rw [h,zero_mul] at oz;contradiction
  constructor
  · rintro ⟨t,m,n⟩ ⟨t',m',n'⟩ h
    obtain ⟨a,b⟩ := Prod.ext_iff.mp h
    have lead := congrArg E a
    change E ((t.val:ℤ)-k.natAbs*m)=E ((t'.val:ℤ)-k.natAbs*m') at lead
    rw [first,first] at lead
    obtain ⟨mm,tt⟩ := Prod.ext_iff.mp lead
    have same : m=m' := neg_inj.mp mm
    change t=t' at tt
    subst m';subst t'
    have third := (mul_right_inj' orientNZ).mp b
    change s*m-n=s*m-n' at third
    have sameN : n=n' := by omega
    rw [sameN]
  · rintro ⟨i,j⟩
    let t := (E i).2
    let m := -(E i).1
    refine ⟨(t,m,s*m-orientation k*j),Prod.ext ?_ ?_⟩
    · have h := E.symm_apply_apply i
      change (E i).1*(k.natAbs:ℤ)+((E i).2.val:ℤ)=i at h
      change ((E i).2.val:ℤ)-(k.natAbs:ℤ)*(-(E i).1)=i
      linarith only [h]
    · change orientation k*(s*m-(s*m-orientation k*j))=j
      rw [sub_sub_cancel,←mul_assoc,oz,one_mul]

def asLattice (s k : ℤ) (kn : k≠0) := Equiv.ofBijective (index s k) (indexBijective s k kn)

variable (g : Geometry) (n : ℕ) (r : Root g n)
abbrev Tags := Fin r.k.natAbs × (ℤ×ℤ)
def point (p : Tags g n r) : ℚ×ℚ := grid g n r (index (slopePower g n) r.k p)

theorem rightIndex (p : Tags g n r) :
    slopePower g n*(index (slopePower g n) r.k p).1+r.k*(index (slopePower g n) r.k p).2 =
      slopePower g n*(p.1.val:ℤ)-(r.k.natAbs:ℤ)*p.2.2 := by
  have h := (orient r.k (kNonzero g n r)).2
  change _*(↑p.1.val-↑r.k.natAbs*p.2.1)+r.k*(orientation r.k*(_*p.2.1-p.2.2))=_
  rw [←mul_assoc r.k,h];ring

theorem pointInj : Function.Injective (point g n r) :=
  (injectiveGrid g n r).comp (indexBijective _ _ (kNonzero g n r)).1

theorem support : Set.range (target (n:=n) g) ∩ allowed g n r=Set.range (point g n r) := by
  rw [CoefficientPhaseLattice.support]
  ext j;constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨p,hh⟩ := (indexBijective (slopePower g n) r.k (kNonzero g n r)).2 i
    exact ⟨p,congrArg (grid g n r) hh⟩
  · rintro ⟨p,rfl⟩;exact ⟨_,rfl⟩

end CoefficientRectangles
#print axioms CoefficientRectangles.support
#print axioms CoefficientRectangles.rightIndex
