module

public import CantorRawQuinticMass

@[expose] public section

/-! Astra 6.2. The raw-order fibre used by the actual recognizer is
a disjoint union of affine quintic classes. The exact stabilizer
denominators already occur in its finite coefficient population. -/
noncomputable section
namespace CantorRawQuinticFibre
open Finset Polynomial CantorRawQuinticOrbit CantorRawQuinticMass
open CantorPointCountField (Base)
open scoped Polynomial Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {p : ℕ} [Fact p.Prime] [NeZero p] [Fact (1<p)]

def allModels (p : ℕ) [Fact p.Prime] [NeZero p] : Finset (Base p)[X] :=
  (Finset.univ.image (fun c : Fin 6→Base p=>CoefficientFibres.pack c)).filter
    (fun f=>f.natDegree=5 ∧ Squarefree f)

theorem memAllModels {f : (Base p)[X]} :
    f∈allModels p ↔ f.natDegree=5 ∧ Squarefree f := by
  constructor
  · exact fun h=>(mem_filter.mp h).2
  · intro h
    have deg : f.degree < (6:ℕ) := (natDegree_lt_iff_degree_lt h.2.ne_zero).mp (by omega)
    let c : Fin 6→Base p := fun i=>f.coeff i
    exact mem_filter.mpr ⟨mem_image.mpr ⟨c,mem_univ _,CoefficientFibres.packPolynomial _ _ deg⟩,h⟩

def orderFibre (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (t : ℕ) :
    Finset (Base p)[X] :=
  (allModels p).filter (fun f=>GuardedCantorPopulation.orderOf f=t)

theorem memOrderFibre {f : (Base p)[X]} {t : ℕ} :
    f∈orderFibre p t ↔ f.natDegree=5 ∧ Squarefree f ∧ GuardedCantorPopulation.orderOf f=t := by
  simp only [orderFibre,mem_filter,memAllModels,and_assoc]

def orbitClasses (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (t : ℕ) :
    Finset (Finset (Base p)[X]) := (orderFibre p t).image orbit

theorem byOrbit {f g : (Base p)[X]} (two : (2:Base p)≠0) {t : ℕ}
    (hf : f∈orderFibre p t) (hg : g∈orbit f) : g∈orderFibre p t := by
  obtain ⟨nd,sf,order⟩ := memOrderFibre.mp hf
  obtain ⟨gd,gs,first,second⟩ := orbitPointCount hg
  have h₁ := CantorPointCountFibres.reduced_point_count_twice f two sf
  have h₂ := CantorPointCountFibres.reduced_point_count_twice g two (gs sf)
  rw [first,second,←h₁] at h₂
  have equivalent : GuardedCantorPopulation.orderOf g=GuardedCantorPopulation.orderOf f := by
    change Nat.card (GuardedCantorAffine.Reduced g)=Nat.card (GuardedCantorAffine.Reduced f)
    omega
  exact memOrderFibre.mpr ⟨gd.trans nd,gs sf,equivalent.trans order⟩

theorem partition (two : (2:Base p)≠0) (t : ℕ) :
    (orbitClasses p t).biUnion id=orderFibre p t := by
  ext f
  constructor
  · intro h
    obtain ⟨c,hc,hf⟩ := mem_biUnion.mp h
    obtain ⟨g,go,rfl⟩ := mem_image.mp hc
    exact byOrbit two go hf
  · intro h
    exact mem_biUnion.mpr ⟨orbit f,mem_image.mpr ⟨f,h,rfl⟩,
      memOrbit.mpr ⟨identity,transformIdentity f⟩⟩

theorem cardPartition (two : (2:Base p)≠0) (t : ℕ) :
    (orderFibre p t).card=∑ c∈orbitClasses p t,c.card := by
  rw [←partition two t]
  apply card_biUnion
  intro x hx y hy neq
  obtain ⟨f,_fo,rfl⟩ := mem_image.mp hx
  obtain ⟨g,_go,rfl⟩ := mem_image.mp hy
  exact (identicalOrDisjoint f g).resolve_left neq

def representative {t : ℕ} (c : ↥(orbitClasses p t)) : (Base p)[X] :=
  Classical.choose (mem_image.mp c.2)

theorem representativeFibre {t : ℕ} (c : ↥(orbitClasses p t)) :
    representative c∈orderFibre p t :=
  (Classical.choose_spec (mem_image.mp c.2)).1

theorem representativeOrbit {t : ℕ} (c : ↥(orbitClasses p t)) :
    orbit (representative c)=c.val :=
  (Classical.choose_spec (mem_image.mp c.2)).2

private theorem realWeight {q c s : ℕ} (q1 : 1≤q) (s0 : 0<s)
    (e : c*s=q*(q-1)^2) : (c:ℝ)=(q:ℝ)*((q:ℝ)-1)^2/(s:ℝ) := by
  apply (eq_div_iff (Nat.cast_pos.mpr s0).ne').mpr
  have overR := congrArg (fun n : ℕ=>(n:ℝ)) e
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub q1,Nat.cast_one] using overR

theorem exactWeight (two : (2:Base p)≠0) (t : ℕ) :
    ((orderFibre p t).card:ℝ) =
      (p:ℝ)*((p:ℝ)-1)^2 *
        ∑ c : ↥(orbitClasses p t),1/(stabilizerSize (representative c):ℝ) := by
  have fact := (Fact.out : p.Prime).one_lt
  have ph : 1≤p := fact.le
  have term (c : ↥(orbitClasses p t)) :
      (c.val.card:ℝ)=(p:ℝ)*((p:ℝ)-1)^2/(stabilizerSize (representative c):ℝ) := by
    have ident := primeExact (representative c)
    rw [representativeOrbit] at ident
    exact realWeight ph (stabilizerPositive (representative c)) ident
  rw [cardPartition two t,Nat.cast_sum,←Finset.sum_attach]
  rw [←Finset.univ_eq_attach,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [term,mul_one_div]

theorem rawCountOfOrbits (two : (2:Base p)≠0) (t : ℕ) :
    p*(p-1)^2*(orbitClasses p t).card≤40*(orderFibre p t).card := by
  have term (c : ↥(orbitClasses p t)) : p*(p-1)^2≤40*c.val.card := by
    rw [←representativeOrbit c]
    obtain ⟨nd,sf,_or⟩ := memOrderFibre.mp (representativeFibre c)
    exact rawMultiplicity _ nd sf
  rw [cardPartition two t,Finset.mul_sum,←Finset.sum_attach]
  calc
    _ = ∑ _c∈(orbitClasses p t).attach,p*(p-1)^2 := by
      simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun c _=>term c)

end CantorRawQuinticFibre
#print axioms CantorRawQuinticFibre.exactWeight
#print axioms CantorRawQuinticFibre.rawCountOfOrbits
