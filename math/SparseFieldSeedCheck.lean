module

public import SparseSolverField
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.Data.List.Range

@[expose] public section

/-! Astra 6.2. A deterministic polynomial seed for the sparse solver.
The irreducibility checks use only repeated squares reduced modulo the
candidate and polynomial gcds, with no huge Frobenius polynomial built. -/
noncomputable section
namespace SparseFieldSeedCheck
open Finset Polynomial SparseSolverField
open scoped Classical Polynomial BigOperators
set_option maxHeartbeats 2200000

abbrev BPoly := (ZMod 2)[X]

private theorem positive_irred {f : BPoly} (ir : Irreducible f) : 0<f.natDegree := by
  by_contra not
  have z : f.natDegree=0 := by omega
  exact ir.1 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ir.ne_zero,z]; rfl))

theorem divides_frobenius {f : BPoly} (monic : f.Monic) (ir : Irreducible f) :
    f ∣ X^(2^f.natDegree)-X := by
  let s : Seed f.natDegree := ⟨f,monic,ir,rfl⟩
  letI : Field s.Scalar := s.scalarField
  letI : Fintype s.Scalar := s.scalarFinite
  let a : s.Scalar := AdjoinRoot.root f
  have eq : a^(2^f.natDegree)=a := by
    have h := FiniteField.pow_card a
    rwa [s.cardinality] at h
  apply (AdjoinRoot.mk_eq_zero (f:=f)).mp
  rw [map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero]
  exact eq

theorem does_not_divide_earlier {f : BPoly} (monic : f.Monic) (ir : Irreducible f)
    {i : ℕ} (ip : 0 < i) (early : i < f.natDegree) :
    ¬ f ∣ X^(2^i)-X := by
  intro bad
  let s : Seed f.natDegree := ⟨f,monic,ir,rfl⟩
  letI : Field s.Scalar := s.scalarField
  letI : Fintype s.Scalar := s.scalarFinite
  letI : Fact (Irreducible f) := ⟨ir⟩
  letI : CharP s.Scalar 2 := (Algebra.charP_iff (ZMod 2) s.Scalar 2).mp inferInstance
  let a : s.Scalar := AdjoinRoot.root f
  have power : a^(2^i)=a := by
    have canon : AdjoinRoot.mk f (X^(2^i)-X)=0 := (AdjoinRoot.mk_eq_zero).mpr bad
    simpa only [a,map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero] using canon
  let fr := iterateFrobenius s.Scalar 2 i
  have onPolys : fr.comp (AdjoinRoot.mk f)=AdjoinRoot.mk f := by
    apply Polynomial.ringHom_ext
    · intro b
      change fr (AdjoinRoot.mk f (Polynomial.C b))=_
      rw [AdjoinRoot.mk_C]
      change (algebraMap (ZMod 2) s.Scalar b)^(2^i)=_
      rw [←map_pow,ZMod.pow_card_pow]
      rfl
    · exact power
  have every (x : s.Scalar) : x^(2^i)=x := by
    obtain ⟨p,px⟩ := AdjoinRoot.mk_surjective (g:=f) x
    rw [←px]
    exact RingHom.congr_fun onPolys p
  let h : s.Scalar[X] := X^(2^i)-X
  have hn : h≠0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ ip.ne' (by decide)
  have all : (univ : Finset s.Scalar) ⊆ h.roots.toFinset := by
    intro x _
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hn).mpr
    simp only [h,IsRoot,eval_sub,eval_pow,eval_X,every x,sub_self]
  have cnt := (card_le_card all).trans ((Multiset.toFinset_card_le _).trans (card_roots' h))
  rw [card_univ,s.cardinality] at cnt
  have limit : h.natDegree=2^i := FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ ip.ne' (by decide)
  rw [limit] at cnt
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) early)) cnt

theorem criterion {f : BPoly} (monic : f.Monic) (pos : 0<f.natDegree) :
    Irreducible f ↔ ∀ i : ℕ, 0 < i → i ≤ f.natDegree / 2 → IsCoprime f (X^(2^i)-X) := by
  constructor
  · intro ir i ip limit
    rcases EuclideanDomain.dvd_or_coprime f (X^(2^i)-X) ir with h|h
    · have small : i<f.natDegree := by omega
      exact (does_not_divide_earlier monic ir ip small h).elim
    · exact h
  · intro all
    refine ⟨not_isUnit_of_natDegree_pos f pos,?_⟩
    intro a b eq
    by_contra no
    have na : ¬IsUnit a := fun au=>no (Or.inl au)
    have nb : ¬IsUnit b := fun bu=>no (Or.inr bu)
    have az : a≠0 := fun z=>monic.ne_zero (by simp [eq,z])
    have bz : b≠0 := fun z=>monic.ne_zero (by simp [eq,z])
    have sum := congrArg natDegree eq
    rw [natDegree_mul az bz] at sum
    have lower : ∃ g : BPoly,g ∣ f ∧ g≠0 ∧ ¬IsUnit g ∧ g.natDegree≤f.natDegree/2 := by
      by_cases h : a.natDegree≤b.natDegree
      · exact ⟨a,⟨b,eq⟩,az,na,by omega⟩
      · exact ⟨b,⟨a,by simpa only [mul_comm] using eq⟩,bz,nb,by omega⟩
    obtain ⟨g,gdiv,gnz,gnu,small⟩ := lower
    obtain ⟨j,jmonic,jir,jdiv⟩ := Polynomial.exists_monic_irreducible_factor g gnu
    have compact := (natDegree_le_of_dvd jdiv gnz).trans small
    have cop := all _ (positive_irred jir) compact
    exact jir.1 (cop.isUnit_of_dvd' (jdiv.trans gdiv) (divides_frobenius jmonic jir))

def squareResidue (f : BPoly) : ℕ→BPoly
  | 0 => X %ₘ f
  | i+1 => (squareResidue f i)^2 %ₘ f

theorem residue_map {f : BPoly} (monic : f.Monic) (i : ℕ) :
    AdjoinRoot.mk f (squareResidue f i)=AdjoinRoot.mk f (X^(2^i)) := by
  have rem (p : BPoly) : AdjoinRoot.mk f (p %ₘ f)=AdjoinRoot.mk f p :=
    (AdjoinRoot.modByMonicHom_mk monic p).symm ▸ AdjoinRoot.mk_leftInverse monic (AdjoinRoot.mk f p)
  induction i with
  | zero => simpa only [squareResidue,pow_zero,pow_one] using rem X
  | succ i ih =>
    change AdjoinRoot.mk f ((squareResidue f i)^2 %ₘ f)=AdjoinRoot.mk f (X^(2^(i+1)))
    rw [rem,show 2^(i+1)=2^i*2 from pow_succ _ _,pow_mul,map_pow,map_pow,ih]

theorem gcd_equiv {f : BPoly} (monic : f.Monic) (i : ℕ) :
    ((EuclideanDomain.gcd f (squareResidue f i-X)).natDegree=0) ↔
      IsCoprime f (X^(2^i)-X) := by
  have hn : EuclideanDomain.gcd f (squareResidue f i-X)≠0 := by
    intro z
    have d := EuclideanDomain.gcd_dvd_left f (squareResidue f i-X)
    rw [z,zero_dvd_iff] at d
    exact monic.ne_zero d
  have cop : IsCoprime f (squareResidue f i-X) ↔ IsCoprime f (X^(2^i)-X) := by
    obtain ⟨q,eq⟩ := (AdjoinRoot.mk_eq_mk.mp (residue_map monic i))
    have shift : squareResidue f i-X=(X^(2^i)-X)+f*q := by
      rw [←eq]
      ring
    rw [shift]
    exact ⟨fun h=>h.of_add_mul_left_right,fun h=>h.add_mul_left_right q⟩
  rw [←cop,←EuclideanDomain.gcd_isUnit_iff,isUnit_iff_degree_eq_zero,degree_eq_natDegree hn]
  norm_cast

def irreducibilityCheck (f : BPoly) : Bool :=
  (List.range (f.natDegree/2)).all (fun i=>decide ((EuclideanDomain.gcd f (squareResidue f (i+1)-X)).natDegree=0))

theorem check_iff {f : BPoly} (monic : f.Monic) (pos : 0<f.natDegree) :
    irreducibilityCheck f=true ↔ Irreducible f := by
  rw [criterion monic pos]
  unfold irreducibilityCheck
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h i ip small
    have hi := h (i-1) (by omega)
    rw [show i-1+1=i by omega] at hi
    exact (gcd_equiv monic i).mp hi
  · intro h i small
    exact (gcd_equiv monic (i+1)).mpr (h _ (by omega) (by omega))

end SparseFieldSeedCheck
#print axioms SparseFieldSeedCheck.check_iff
