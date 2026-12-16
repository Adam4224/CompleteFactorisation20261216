module

public import CantorRawQuinticOrbit
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Astra 6.2. Exact raw model counts in an affine quintic class and
a uniform bound for its stabilizer from the actual five roots. -/
noncomputable section
namespace CantorRawQuinticMass
open Polynomial CantorRawQuinticOrbit
open scoped Polynomial Classical

variable {K : Type*} [Field K] [Fintype K]

def orbit (f : K[X]) : Finset K[X] :=
  Finset.univ.image (fun m : Move K=>transform m f)

theorem memOrbit {f g : K[X]} : g∈orbit f ↔ ∃m : Move K,transform m f=g := by
  simp only [orbit,Finset.mem_image,Finset.mem_univ,true_and]

abbrev Stabilizer (f : K[X]) := {m : Move K // transform m f=f}

def stabilizerSize (f : K[X]) : ℕ := Fintype.card (Stabilizer f)

theorem stabilizerPositive (f : K[X]) : 0<stabilizerSize f :=
  Fintype.card_pos_iff.mpr ⟨⟨identity,transformIdentity f⟩⟩

private def orbitMap (f : K[X]) (m : Move K) : ↥(orbit f) :=
  ⟨transform m f,Finset.mem_image.mpr ⟨m,Finset.mem_univ _,rfl⟩⟩

private theorem orbitMember {f : K[X]} (g : ↥(orbit f)) :
    ∃m : Move K,orbitMap f m=g := by
  obtain ⟨m,_all,h⟩ := Finset.mem_image.mp g.2
  exact ⟨m,Subtype.ext h⟩

private def equivFibre (f : K[X]) (m : Move K) :
    {n : Move K // orbitMap f n=orbitMap f m} ≃ Stabilizer f where
  toFun := fun n=>⟨compose n.1 (reverse m),by
    have eq : transform n.1 f=transform m f := congrArg Subtype.val n.2
    rw [←transformCompose,eq,transformCompose,composeRight,transformIdentity]⟩
  invFun := fun n=>⟨compose n.1 m,Subtype.ext (by
    change transform (compose n.1 m) f=transform m f
    rw [←transformCompose,n.2])⟩
  left_inv n := Subtype.ext (by simp only [composeAssoc,composeLeft,identityRight])
  right_inv n := Subtype.ext (by simp only [composeAssoc,composeRight,identityRight])

theorem exactMass (f : K[X]) :
    (orbit f).card * Fintype.card (Stabilizer f) =
      Fintype.card K * (Fintype.card K-1)^2 := by
  have size : Fintype.card (Move K)=
      Fintype.card K * (Fintype.card K-1)^2 := by
    simp only [Fintype.card_prod,Fintype.card_units]
    ring
  have mass := Fintype.card_congr (Equiv.sigmaFiberEquiv (orbitMap f))
  rw [Fintype.card_sigma,size] at mass
  have localSize (g : ↥(orbit f)) :
      Fintype.card {n : Move K // orbitMap f n=g}= Fintype.card (Stabilizer f) := by
    obtain ⟨m,hm⟩ := orbitMember g
    subst g
    exact Fintype.card_congr (equivFibre f m)
  simpa only [localSize,Finset.sum_const,Finset.card_univ,Fintype.card_coe,Nat.nsmul_eq_mul] using mass

theorem sameOrbit {f g : K[X]} (hg : g∈orbit f) : orbit g=orbit f := by
  obtain ⟨m,_hm,rfl⟩ := Finset.mem_image.mp hg
  apply Finset.ext
  intro h
  constructor
  · intro hh
    obtain ⟨n,_hn,rfl⟩ := Finset.mem_image.mp hh
    exact Finset.mem_image.mpr ⟨compose m n,Finset.mem_univ _,(transformCompose m n f).symm⟩
  · intro hh
    obtain ⟨n,_hn,rfl⟩ := Finset.mem_image.mp hh
    refine Finset.mem_image.mpr ⟨compose (reverse m) n,Finset.mem_univ _,?_⟩
    rw [transformCompose,←composeAssoc,composeRight,identityLeft]

theorem identicalOrDisjoint (f g : K[X]) : orbit f=orbit g ∨ Disjoint (orbit f) (orbit g) := by
  by_cases h : Disjoint (orbit f) (orbit g)
  · exact Or.inr h
  · apply Or.inl
    obtain ⟨a,af,ag⟩ := Finset.not_disjoint_iff.mp h
    exact (sameOrbit af).symm.trans (sameOrbit ag)

private theorem eq_affine {L : Type*} [Field L] {x y a b c d : L} (xy : x≠y)
    (hx : a*x+b=c*x+d) (hy : a*y+b=c*y+d) : a=c ∧ b=d := by
  have z : (a-c)*(x-y)=0 := by linear_combination hx-hy
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr xy))
  exact ⟨e,by simpa only [e,add_right_inj] using hx⟩

private theorem scalar_eq {f : K[X]} (f0 : f≠0) (m n : Stabilizer f)
    (slope : m.1.2.1=n.1.2.1) (offset : m.1.2.2=n.1.2.2) :
    (m.1.1:K)^2=(n.1.1:K)^2 := by
  have divide : linear m.1=linear n.1 := by simp only [linear,slope,offset]
  have eq := m.2.trans n.2.symm
  simp only [transform,divide] at eq
  have fNon : f.comp (linear n.1)≠0 := by
    intro z
    have zero := congrArg (fun g : K[X]=> g.comp (linear (reverse n.1))) z
    change (f.comp (linear n.1)).comp (linear (reverse n.1)) =
      (0:K[X]).comp (linear (reverse n.1)) at zero
    rw [comp_assoc,linearCompose,composeRight,linearIdentity,comp_X,zero_comp] at zero
    exact f0 zero
  exact C_injective (mul_right_cancel₀ fNon eq)

private theorem transformedRootOfFix {L : Type*} [Field L] (i : K→+*L)
    {f : K[X]} (m : Stabilizer f) {x : L} (hx : (f.map i).eval x=0) :
    (f.map i).eval (i (m.1.2.1:K)*x+i m.1.2.2)=0 := by
  have eq := congrArg (fun g : K[X] => (g.map i).eval x) m.2
  simp only [transformMap,evalTransform,moveMap,Units.coe_map,RingHom.toMonoidHom_eq_coe] at eq
  have scale : (i (m.1.1:K))^2≠0 :=
    pow_ne_zero _ ((_root_.map_ne_zero i).mpr (Units.ne_zero _))
  exact (mul_eq_zero.mp (eq.trans hx)).resolve_left scale

theorem stabilizerBound {f : K[X]} (degreeFive : f.natDegree=5) (sf : Squarefree f) :
    Fintype.card (Stabilizer f)≤40 := by
  let E := AlgebraicClosure K
  let i : K →+* E := algebraMap K E
  let roots : Finset E := ((f.map i).roots).toFinset
  have separable : f.Separable := PerfectField.separable_iff_squarefree.mpr sf
  have splits : (f.map i).Splits := IsAlgClosed.splits _
  have card : roots.card=5 := by
    dsimp only [roots]
    rw [Multiset.toFinset_card_of_nodup (nodup_roots separable.map),
      ←splits.natDegree_eq_card_roots,natDegree_map_eq_of_injective i.injective,degreeFive]
  have mapNon : f.map i≠0 := map_ne_zero sf.ne_zero
  obtain ⟨x,xr,y,yr,xy⟩ := Finset.one_lt_card.mp (show 1<roots.card by omega)
  have xzero : (f.map i).eval x=0 := (mem_roots mapNon).mp (Multiset.mem_toFinset.mp xr)
  have yzero : (f.map i).eval y=0 := (mem_roots mapNon).mp (Multiset.mem_toFinset.mp yr)
  let hits := roots.offDiag
  let hit : Stabilizer f → ↥hits := fun m=>
    ⟨(i (m.1.2.1:K)*x+i m.1.2.2,i (m.1.2.1:K)*y+i m.1.2.2),Finset.mem_offDiag.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots mapNon).mpr (transformedRootOfFix i m xzero)),
        Multiset.mem_toFinset.mpr ((mem_roots mapNon).mpr (transformedRootOfFix i m yzero)),by
        intro e
        exact xy (mul_left_cancel₀ ((_root_.map_ne_zero i).mpr (Units.ne_zero _))
          (add_right_cancel e))⟩⟩
  have fibre (z : ↥hits) : Fintype.card {m : Stabilizer f // hit m=z}≤2 := by
    by_cases nonempty : Nonempty {m : Stabilizer f // hit m=z}
    · let fixed := Classical.choice nonempty
      let g : K[X] := X^2-C ((fixed.1.1.1:K)^2)
      have fixed_degree : g.natDegree=2 := by
        dsimp only [g]
        rw [natDegree_sub_eq_left_of_natDegree_lt (by simp)]
        simp
      have g0 : g≠0 := by intro h; rw [h,natDegree_zero] at fixed_degree; omega
      have eqPair (m : {m : Stabilizer f // hit m=z}) :
          m.1.1.2.1=fixed.1.1.2.1 ∧ m.1.1.2.2=fixed.1.1.2.2 := by
        have e : (hit m.1).1=(hit fixed.1).1 :=
          congrArg Subtype.val (m.2.trans fixed.2.symm)
        have check := eq_affine xy (congrArg Prod.fst e) (congrArg Prod.snd e)
        exact ⟨Units.ext (i.injective check.1),i.injective check.2⟩
      let key : {m : Stabilizer f // hit m=z} → ↥g.roots.toFinset := fun m=>
        ⟨(m.1.1.1:K),Multiset.mem_toFinset.mpr ((mem_roots g0).mpr (by
          have eq := scalar_eq sf.ne_zero m.1 fixed.1 (eqPair m).1 (eqPair m).2
          simp only [IsRoot,g,eval_sub,eval_pow,eval_X,eval_C,eq,sub_self]))⟩
      have keyInj : Function.Injective key := by
        intro m n e
        have u : m.1.1.1=n.1.1.1 := Units.ext (congrArg Subtype.val e)
        exact Subtype.ext (Subtype.ext (Prod.ext u
          (Prod.ext ((eqPair m).1.trans (eqPair n).1.symm) ((eqPair m).2.trans (eqPair n).2.symm))))
      exact (Fintype.card_le_of_injective key keyInj).trans (by
        rw [Fintype.card_coe]
        exact (Multiset.toFinset_card_le _).trans (by simpa only [fixed_degree] using card_roots' g))
    · haveI : IsEmpty {m : Stabilizer f // hit m=z} := not_nonempty_iff.mp nonempty
      simp
  have count := Fintype.card_congr (Equiv.sigmaFiberEquiv hit)
  rw [Fintype.card_sigma] at count
  rw [←count]
  calc
    _ ≤ ∑_ : ↥hits,2 := Finset.sum_le_sum (fun x _=>fibre x)
    _ = 40 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
        hits,Finset.offDiag_card,card]
      norm_num

theorem rawMultiplicity {p : ℕ} [Fact p.Prime] [NeZero p]
    (f : (CantorPointCountField.Base p)[X]) (degreeFive : f.natDegree=5) (sf : Squarefree f) :
    p*(p-1)^2≤40*(orbit f).card := by
  have h := Nat.mul_le_mul_left (orbit f).card (stabilizerBound degreeFive sf)
  rw [exactMass,ZMod.card,mul_comm _ (40:ℕ)] at h
  exact h

theorem primeExact {p : ℕ} [Fact p.Prime] [NeZero p]
    (f : (CantorPointCountField.Base p)[X]) :
    (orbit f).card*stabilizerSize f=p*(p-1)^2 := by
  simpa only [ZMod.card,stabilizerSize] using exactMass f

theorem orbitPointCount {p : ℕ} [Fact p.Prime] [NeZero p]
    {f g : (CantorPointCountField.Base p)[X]} (h : g∈orbit f) :
    g.natDegree=f.natDegree ∧ (Squarefree f → Squarefree g) ∧
      CantorPointCountFibres.projectiveCountOne g=CantorPointCountFibres.projectiveCountOne f ∧
      CantorPointCountFibres.projectiveCountTwo g=CantorPointCountFibres.projectiveCountTwo f := by
  obtain ⟨m,rfl⟩ := memOrbit.mp h
  exact ⟨degree m f,squarefree m,sameCounts m f⟩

end CantorRawQuinticMass
#print axioms CantorRawQuinticMass.exactMass
#print axioms CantorRawQuinticMass.stabilizerBound
#print axioms CantorRawQuinticMass.rawMultiplicity
#print axioms CantorRawQuinticMass.orbitPointCount
