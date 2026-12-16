module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The preselected binary polynomial needs no random
success event. The printed Frobenius gcd tests detect irreducibility
and the complete monic enumeration has exactly two choices per bit. -/
noncomputable section
namespace PhysicalBinarySeed
open Finset Polynomial
open scoped Classical BigOperators Polynomial
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000

instance primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def fieldTest (i : ℕ) : (ZMod 2)[X] := X^(2^i)-X

def checks (d : ℕ) (f : (ZMod 2)[X]) : Prop :=
  ∀ i∈Icc 1 (d/2),IsCoprime f (fieldTest i)

theorem seedExists (d : ℕ) (dp : 0<d) :
    ∃ f : (ZMod 2)[X],f.Monic ∧ f.natDegree=d ∧ Irreducible f := by
  let E := GaloisField 2 d
  obtain ⟨x,gen⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) E
  have int := IsIntegral.of_finite (ZMod 2) x
  have eq := (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) x).mp gen
  have dim : Module.finrank (ZMod 2) E=d := GaloisField.finrank 2 dp.ne'
  exact ⟨minpoly (ZMod 2) x,minpoly.monic int,eq.trans dim,minpoly.irreducible int⟩

private theorem irreducibleDividesTest {f : (ZMod 2)[X]} (hf : Irreducible f) :
    f ∣ fieldTest f.natDegree := by
  have divides := hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl f.natDegree)
  simpa [fieldTest, Nat.card_eq_fintype_card, ZMod.card] using divides

private theorem degreeOfDivisor {f : (ZMod 2)[X]} (_hm : f.Monic) (hf : Irreducible f)
    {i : ℕ} (ipos : 0 < i) (dvd : f ∣ fieldTest i) : f.natDegree ≤ i := by
  have divides : f ∣ X ^ Nat.card (ZMod 2) ^ i - X := by
    simpa [fieldTest, Nat.card_eq_fintype_card, ZMod.card] using dvd
  exact Nat.le_of_dvd ipos (hf.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X divides)

theorem passes_iff {f : (ZMod 2)[X]} (hm : f.Monic) (dpos : 0<f.natDegree) :
    checks f.natDegree f ↔ Irreducible f := by
  constructor
  · intro check
    have one : f≠1 := by
      intro e
      rw [e,natDegree_one] at dpos
      exact (Nat.lt_irrefl _ dpos)
    apply (hm.irreducible_iff_lt_natDegree_lt one).mpr
    intro q qm hdegree div
    obtain ⟨qlow,qhi⟩ := mem_Ioc.mp hdegree
    have notUnit : ¬IsUnit q := by
      intro h
      exact (Nat.ne_of_gt qlow) (natDegree_eq_zero_of_isUnit h)
    obtain ⟨g,gi,gq⟩ := WfDvdMonoid.exists_irreducible_factor notUnit qm.ne_zero
    have dlow := gi.natDegree_pos
    have dhi := (natDegree_le_of_dvd gq qm.ne_zero).trans qhi
    have test := check g.natDegree (mem_Icc.mpr ⟨dlow,dhi⟩)
    exact gi.not_isUnit (test.isUnit_of_dvd' (gq.trans div) (irreducibleDividesTest gi))
  · intro ir i hi
    apply ir.coprime_iff_not_dvd.mpr
    intro dvd
    obtain ⟨lo,hi⟩ := mem_Icc.mp hi
    have degree := degreeOfDivisor hm ir lo dvd
    omega

def candidate (d : ℕ) (c : Fin d→ZMod 2) : (ZMod 2)[X] :=
  X^d+∑ i : Fin d,monomial i.val (c i)

private theorem candidateCoeff (d : ℕ) (c : Fin d→ZMod 2) (i : Fin d) :
    (candidate d c).coeff i.val=c i := by
  simp only [candidate,coeff_add,coeff_X_pow,if_neg i.isLt.ne,if_neg i.isLt.ne.symm,zero_add,
    finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    exact if_neg (fun e=>h (Fin.ext e))
  · simp

private theorem candidateTop (d : ℕ) (c : Fin d→ZMod 2) :
    (candidate d c).coeff d=1 := by
  simp only [candidate,coeff_add,coeff_X_pow,if_pos rfl,if_true,finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  have z : (∑i : Fin d,if i.val=d then c i else 0)=0 :=
    sum_eq_zero (fun i _=>if_neg i.isLt.ne)
  rw [z,add_zero]

private theorem candidateOutside (d : ℕ) (c : Fin d→ZMod 2) {j : ℕ} (hd : d<j) :
    (candidate d c).coeff j=0 := by
  simp only [candidate,coeff_add,coeff_X_pow,if_neg hd.ne,if_neg hd.ne.symm,zero_add,finsetSum_coeff,
    coeff_monomial,Finsupp.single_apply]
  exact sum_eq_zero (fun i _=>if_neg (i.isLt.trans hd).ne)

theorem candidateDegree (d : ℕ) (c : Fin d→ZMod 2) : (candidate d c).natDegree=d := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi=>candidateOutside d c hi)
  · apply le_natDegree_of_ne_zero
    rw [candidateTop]
    exact one_ne_zero

theorem candidateMonic (d : ℕ) (c : Fin d→ZMod 2) : (candidate d c).Monic := by
  unfold Monic leadingCoeff
  rw [candidateDegree,candidateTop]

theorem listedAll {d : ℕ} {f : (ZMod 2)[X]} (hm : f.Monic) (hd : f.natDegree=d) :
    candidate d (fun i=>f.coeff i.val)=f := by
  ext j
  by_cases a : j<d
  · exact candidateCoeff d _ ⟨j,a⟩
  · have le : d≤j := Nat.le_of_not_lt a
    obtain h|h := le.eq_or_lt
    · subst j
      rw [candidateTop,←hd]
      exact hm.symm
    · rw [candidateOutside d _ h,coeff_eq_zero_of_natDegree_lt (hd ▸ h)]

def catalog (d : ℕ) : List (ZMod 2)[X] :=
  (Finset.univ : Finset (Fin d→ZMod 2)).toList.map (candidate d)

theorem catalog_length (d : ℕ) : (catalog d).length=2^d := by
  simp only [catalog,List.length_map,Finset.length_toList,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]

def search (d : ℕ) : Option (ZMod 2)[X] :=
  (catalog d).find? (fun f=>decide (checks d f))

theorem search_complete (d : ℕ) (dp : 0<d) :
    ∃ f,search d=some f ∧ f.Monic ∧ f.natDegree=d ∧ Irreducible f := by
  obtain ⟨f,fm,fd,fi⟩ := seedExists d dp
  have good : checks d f := by rw [←fd];exact (passes_iff fm (fd.symm ▸ dp)).mpr fi
  have mem : f∈catalog d :=
    List.mem_map.mpr ⟨(fun i=>f.coeff i.val),Finset.mem_toList.mpr (mem_univ _),listedAll fm fd⟩
  cases e : search d with
  | none =>
    have h := List.find?_eq_none.mp e
    have impossible := h f mem
    simp [good] at impossible
  | some g =>
    have returned : (catalog d).find? (fun q=>decide (checks d q))=some g := e
    have passed : checks d g :=
      of_decide_eq_true (List.find?_some (p:=fun q=>decide (checks d q)) returned)
    have seen := List.mem_of_find?_eq_some returned
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp seen
    have gd := candidateDegree d c
    have gm := candidateMonic d c
    exact ⟨candidate d c,rfl,gm,gd,(passes_iff gm (gd.symm ▸ dp)).mp (gd.symm ▸ passed)⟩

end PhysicalBinarySeed
#print axioms PhysicalBinarySeed.passes_iff
#print axioms PhysicalBinarySeed.search_complete
