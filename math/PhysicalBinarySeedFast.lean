module

public import PhysicalBinarySeed
public import Mathlib.RingTheory.EuclideanDomain

@[expose] public section

/-! Astra 6.2. The deterministic binary seed test needs only modular
squarings and Euclidean gcds of polynomials of bounded degree. -/
noncomputable section
namespace PhysicalBinarySeedFast
open Polynomial Finset PhysicalBinarySeed
open scoped Classical Polynomial BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

def iterate (f : (ZMod 2)[X]) : ℕ→(ZMod 2)[X]
  | 0 => X %ₘ f
  | i+1 => (iterate f i)^2 %ₘ f

private theorem reduce {f : (ZMod 2)[X]} (_hm : f.Monic) (u : (ZMod 2)[X]) :
    AdjoinRoot.mk f (u %ₘ f)=AdjoinRoot.mk f u := by
  rw [Polynomial.modByMonic_eq_sub_mul_div u f,map_sub,map_mul,AdjoinRoot.mk_self,zero_mul,sub_zero]

private theorem iterateImage {f : (ZMod 2)[X]} (hm : f.Monic) :
    ∀ i,AdjoinRoot.mk f (iterate f i)=AdjoinRoot.mk f (X^(2^i)) := by
  intro i
  induction i with
  | zero => simpa only [iterate,pow_zero,pow_one] using reduce hm X
  | succ i ih =>
    rw [iterate,reduce hm,map_pow,ih,pow_succ (2:ℕ) i,pow_mul]
    simp only [map_pow]

theorem boundedDegree {f : (ZMod 2)[X]} (hm : f.Monic) (i : ℕ) :
    (iterate f i).degree<f.degree := by
  cases i <;> unfold iterate <;> exact degree_modByMonic_lt _ hm

private theorem congruentTest {f : (ZMod 2)[X]} (hm : f.Monic) (i : ℕ) :
    f∣fieldTest i-(iterate f i-X) := by
  apply (AdjoinRoot.mk_eq_zero).mp
  rw [fieldTest,map_sub,map_sub,map_sub,iterateImage hm,sub_self]

private theorem coprimeDiff {p a b : (ZMod 2)[X]} (h : p∣a-b) :
    IsCoprime p a ↔ IsCoprime p b := by
  have forward {u v : (ZMod 2)[X]} (e : p∣u-v) (uv : IsCoprime p u) : IsCoprime p v := by
    obtain ⟨c,rel⟩ := e
    obtain ⟨x,y,one⟩ := uv
    refine ⟨x+y*c,y,?_⟩
    have eq : v+p*c=u := by linear_combination -rel
    calc
      _ = x*p+y*(v+p*c) := by ring
      _ = _ := by rw [eq,one]
  constructor
  · exact forward h
  · exact forward (by simpa only [neg_sub] using dvd_neg.mpr h)

def checksFast (d : ℕ) (f : (ZMod 2)[X]) : Prop :=
  ∀i∈Icc 1 (d/2),IsUnit (EuclideanDomain.gcd f (iterate f i-X))

theorem checkAgreement {d : ℕ} {f : (ZMod 2)[X]} (hm : f.Monic) :
    checksFast d f ↔ PhysicalBinarySeed.checks d f := by
  constructor
  · intro fast i hi
    exact (coprimeDiff (congruentTest hm i)).mpr (EuclideanDomain.gcd_isUnit_iff.mp (fast i hi))
  · intro plain i hi
    exact EuclideanDomain.gcd_isUnit_iff.mpr ((coprimeDiff (congruentTest hm i)).mp (plain i hi))

def searchFast (d : ℕ) : Option (ZMod 2)[X] :=
  (catalog d).find? (fun f=>decide (checksFast d f))

theorem sameSeed (d : ℕ) : searchFast d=PhysicalBinarySeed.search d := by
  have monics : ∀ f∈catalog d,f.Monic := by
    intro f mem
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
    exact candidateMonic d c
  have scans (fs : List (ZMod 2)[X]) (h : ∀ f∈fs,f.Monic) :
      fs.find? (fun f=>decide (checksFast d f))=fs.find? (fun f=>decide (PhysicalBinarySeed.checks d f)) := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      have iff := checkAgreement (d:=d) (h f (List.mem_cons_self ..))
      have tail := ih (fun g hg=>h g (List.mem_cons_of_mem _ hg))
      by_cases test : checksFast d f
      · have other := iff.mp test
        simp only [List.find?,decide_eq_true test,decide_eq_true other,if_true]
      · have other : ¬PhysicalBinarySeed.checks d f := fun hp=>test (iff.mpr hp)
        simp only [List.find?,decide_eq_false test,decide_eq_false other,Bool.false_eq_true,if_false,tail]
  exact scans (catalog d) monics

theorem actual (d : ℕ) (positive : 0<d) :
    ∃ f,searchFast d=some f ∧ f.Monic ∧ f.natDegree=d ∧ Irreducible f := by
  rw [sameSeed]
  exact PhysicalBinarySeed.search_complete d positive

end PhysicalBinarySeedFast
#print axioms PhysicalBinarySeedFast.sameSeed
#print axioms PhysicalBinarySeedFast.actual
