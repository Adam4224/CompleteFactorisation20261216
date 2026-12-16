module

public import SelectedColumnParity

@[expose] public section

/-! Astra 6.2. Finite prime/slope labels and probe bits constructed
from the signed row records of a number field. -/
noncomputable section
namespace SelectedFieldColumns
open Finset Polynomial PublicComplete SelectedColumnParity
open scoped NumberField Classical BigOperators
abbrev Label := Σ p : ℕ,ZMod p
variable {N : ℕ} {K : Type*} [Field K] [NumberField K] {I J R : Type*}

def pack (P : Problem N K I J) (h : I→ℤ) : Problem N K I J :=
  {P with pos := fun i => decide (0≤h i), m := fun i => (h i).natAbs}

def normN (P : Problem N K I J) (i : I) := ((P.f.scaleRoots (P.b i)).eval (P.a i)).natAbs
def label (P : Problem N K I J) (i : I) (p : ℕ) : Label :=
  ⟨p,(P.a i:ZMod p)*(P.b i:ZMod p)⁻¹⟩

def labels (P : Problem N K I J) : Finset Label :=
  (P.I.biUnion (fun i => (normN P i).factorization.support.image (label P i))).filter
    (fun z => PublicIdealParity.goodPrime P.g P.A z.1 ∧ P.keep z.1)

def slope (P : Problem N K I J) (z : Label) (i : I) : Prop :=
  (P.b i:ZMod z.1)≠0 ∧ (P.a i:ZMod z.1)=(P.b i:ZMod z.1)*z.2

def idealWeight (P : Problem N K I J) (z : Label) (i : I) : ℕ :=
  if slope P z i then (normN P i).factorization z.1 else 0

def probeWeight (P : Problem N K I J) (j : J) (i : I) : ℕ :=
  if (P.probes j).symbol ((P.a i:ZMod (P.probes j).p)-(P.b i:ZMod (P.probes j).p)*(P.probes j).r)= -1 then 1 else 0

theorem present (P : Problem N K I J) (p : ℕ) [Fact p.Prime] (r : ZMod p) (i : I) (hi : i∈P.I)
    (good : PublicIdealParity.goodPrime P.g P.A p) (kept : P.keep p) (non : idealWeight P ⟨p,r⟩ i≠0) :
    (⟨p,r⟩:Label)∈labels P := by
  have test : slope P ⟨p,r⟩ i := by
    by_contra n;exact non (by simp only [idealWeight,if_neg n])
  have fac : (normN P i).factorization p≠0 := by simpa only [idealWeight,if_pos test] using non
  have eq : (P.a i:ZMod p)*(P.b i:ZMod p)⁻¹=r := by
    rw [test.2];field_simp [test.1]
  apply mem_filter.mpr
  refine ⟨mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨p,Finsupp.mem_support_iff.mpr fac,?_⟩⟩,good,kept⟩
  exact congrArg (fun a : ZMod p => (⟨p,a⟩:Label)) eq

/-- Facts belonging to the field and its individual retained atoms.
No assertion about the parity of a selection is included. -/
structure Prepared (P : Problem N K I J) : Prop where
  odd : (P.A : ZMod 2)=1
  au : (P.Au : ZMod N)=P.A
  atoms : ∀i∈P.I,(P.x i : ZMod N)=(P.a i:ZMod N)-(P.b i:ZMod N)*P.r
  gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K P.beta}=⊤
  degrees : P.f.natDegree=P.g.natDegree
  degree : 2≤P.g.natDegree
  perturbed : P.f=P.base+2*P.G*P.c
  leading : P.f.leadingCoeff=P.A
  binary : Irreducible (BinaryFieldTargets.bin P.base)
  scaled : P.f.scaleRoots P.A=C P.A*P.g
  primitive : ∀i∈P.I,IsCoprime (P.a i) (P.b i)
  denom : ∀i∈P.I,P.b i≠0
  nonzero : ∀i∈P.I,(P.f.scaleRoots (P.b i)).eval (P.a i)≠0
  root : aeval P.point P.g=0
  derivative : IsUnit (aeval P.point (derivative P.g))
  probeA : ∀j,(P.A:ZMod (P.probes j).p)≠0
  probeUnits : ∀j i,i∈P.I → (P.a i:ZMod (P.probes j).p)-(P.b i:ZMod (P.probes j).p)*(P.probes j).r≠0

theorem valid (P : Problem N K I J) (setup : Prepared P)
    (usable : SignedCertificates.Usable P.beta P.f P.A P.keep P.probes)
    (S : Finset R) (e : R→I→ℤ)
    (ideals : ∀z∈labels P,∑k∈S,row P.I (idealWeight P z) (e k)=0)
    (probes : ∀j,∑k∈S,row P.I (probeWeight P j) (e k)=0) :
    Valid (pack P (exponent S e)) := by
  refine ⟨setup.odd,setup.au,setup.atoms,setup.gen,setup.degrees,setup.degree,setup.perturbed,setup.leading,
    setup.binary,setup.scaled,setup.primitive,setup.denom,setup.nonzero,setup.root,setup.derivative,?_,
    usable,setup.probeA,setup.probeUnits,?_⟩
  · intro p inst good kept r
    let z : Label := ⟨p,r⟩
    have dot : ∑k∈S,row P.I (idealWeight P z) (e k)=0 := by
      by_cases hz : z∈labels P
      · exact ideals z hz
      · have zero (i) (hi : i∈P.I) : idealWeight P z i=0 :=
          by_contra (fun non => hz (present P p r i hi good kept non))
        apply sum_eq_zero;intro k _
        exact sum_eq_zero (fun i hi => by simp [zero i hi])
    have even := SelectedColumnParity.even S P.I (idealWeight P z) e dot
    convert even using 1
    apply sum_congr rfl
    intro i _
    simp only [pack, idealWeight, slope, IdealLabels.slopeLabel, normN, z]
    by_cases h : (P.b i : ZMod p) ≠ 0 ∧ (P.a i : ZMod p) = (P.b i : ZMod p) * r <;>
      simp [h]
  · intro j
    have even := SelectedColumnParity.even S P.I (probeWeight P j) e (probes j)
    convert even using 1
    apply sum_congr rfl
    intro i _
    simp only [pack, probeWeight]
    by_cases h : (P.probes j).symbol
      ((P.a i : ZMod (P.probes j).p) - (P.b i : ZMod (P.probes j).p) * (P.probes j).r) = -1
    · simp only [ite_eq_left h, one_mul] <;> exact ite_eq_left h
    · simp only [ite_eq_right h, zero_mul] <;> exact ite_eq_right h

end SelectedFieldColumns
#print axioms SelectedFieldColumns.present
#print axioms SelectedFieldColumns.valid
