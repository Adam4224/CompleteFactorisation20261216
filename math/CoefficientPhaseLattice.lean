module

public import ScalarCoefficientPlane
public import FibreReindex

@[expose] public section

/-! Astra 6.2. Exact rank-two lattice supporting the original coefficient
law after a single root is revealed, including repeated determinant factors. -/
noncomputable section
namespace CoefficientPhaseLattice
open PairGeometry CoefficientFibres EvaluationKernel BinaryCoefficientLaw Polynomial
open scoped Classical Polynomial

def form : (d : ℕ) → (Fin (d+1)→ℤ) → Form d
  | 0,c => .scalar (c 0)
  | d+1,c => .extend (form d (fun i => c i.succ)) (c 0)

theorem formCoeff (d : ℕ) (c : Fin (d+1)→ℤ) (i : Fin (d+1)) :
    (polynomial (form d c)).coeff i=c i := by
  induction d with
  | zero =>
    have hi : i=0 := Fin.ext (by have := i.isLt;omega);subst i;simp [form,polynomial]
  | succ d ih =>
    cases i using Fin.cases with
    | zero => simp [form,polynomial]
    | succ i =>
      simp only [form,polynomial,coeff_add,Fin.val_succ,coeff_X_mul,coeff_C_succ,add_zero]
      exact ih _ i

theorem formPacked (d : ℕ) (c : Fin (d+1)→ℤ) : polynomial (form d c)=pack c := by
  let f := polynomial (form d c)
  have deg : f.degree<(d+1:ℕ) := (degree_le_of_natDegree_le (degreePolynomial _)).trans_lt (by exact_mod_cast (Nat.lt_succ_self d))
  change f=pack c
  rw [←packPolynomial _ f deg]
  exact congrArg pack (funext (formCoeff d c))

theorem associated (n : ℕ) (a b : ℤ) (bn : b≠0) (c : Fin (n+2)→ℤ) :
    ScalarCoefficientPlane.target n a b c=value (form (n+1) c) a b := by
  have h := homogeneousEvaluation (form (n+1) c) a b bn
  rw [formPacked,←ScalarCoefficientPlane.targetRational _ _ bn] at h
  exact_mod_cast h.symm

variable (g : Geometry) (n : ℕ)

def left (c : Fin (n+2)→ℤ) := ScalarCoefficientPlane.target n g.a g.b c
def right (c : Fin (n+2)→ℤ) := ScalarCoefficientPlane.target n g.A g.B c
def slopePower := (slope g.u g.v g.A g.B)^(n+1)

theorem imageExact (v w : ℤ) :
    (∃c : Fin (n+2)→ℤ,left g n c=v ∧ right g n c=w) ↔
      Rel (det g.a g.b g.A g.B) w (slopePower g n*v) := by
  unfold slopePower
  rw [←PairGeometry.image _ _ _ _ _ _ _ _ g.first g.second n]
  constructor
  · rintro ⟨c,h,k⟩
    exact ⟨form _ c,(associated _ _ _ g.hb c).symm.trans h,(associated _ _ _ g.hB c).symm.trans k⟩
  · rintro ⟨f,h,k⟩
    let c (i : Fin (n+2)) := (polynomial f).coeff i
    have deg := (degree_le_of_natDegree_le (degreePolynomial f)).trans_lt
      (show ((n+1:ℕ):WithBot ℕ)<(n+2:ℕ) by exact_mod_cast (show n+1<n+2 by omega))
    have packed : pack c=polynomial f := packPolynomial _ _ deg
    have atv (a b : ℤ) (hb : b≠0) : ScalarCoefficientPlane.target n a b c=value f a b := by
      have e := ScalarCoefficientPlane.targetRational a b hb c
      rw [packed,←homogeneousEvaluation _ _ _ hb] at e
      exact_mod_cast e
    exact ⟨c,(atv _ _ g.hb).trans h,(atv _ _ g.hB).trans k⟩

structure Root (g : Geometry) (n : ℕ) where
  q : ℤ
  k : ℤ
  qpos : 0<q
  detEq : det g.a g.b g.A g.B=q*k
  base : Fin (n+2)→ℤ

variable (r : Root g n)
def leftAt (i : ℤ) := left g n r.base+r.q*i
def rightAt (ij : ℤ×ℤ) := right g n r.base+r.q*(slopePower g n*ij.1+r.k*ij.2)
def grid (ij : ℤ×ℤ) : ℚ×ℚ :=
  ((leftAt g n r ij.1:ℚ)/(g.b:ℚ)^(n+1),(rightAt g n r ij:ℚ)/(g.B:ℚ)^(n+1))
def allowed : Set (ℚ×ℚ) := {j | ∃i : ℤ,j.1=(leftAt g n r i:ℚ)/(g.b:ℚ)^(n+1)}

theorem kNonzero : r.k≠0 := by
  intro z;have h := r.detEq;rw [z,mul_zero] at h;exact g.distinct h

theorem injectiveGrid : Function.Injective (grid g n r) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ eq
  have hb : (g.b:ℚ)^(n+1)≠0 := pow_ne_zero _ (Int.cast_ne_zero.mpr g.hb)
  have hB : (g.B:ℚ)^(n+1)≠0 := pow_ne_zero _ (Int.cast_ne_zero.mpr g.hB)
  obtain ⟨e1,e2⟩ := Prod.ext_iff.mp eq
  have e1' : leftAt g n r i=leftAt g n r i' := by exact_mod_cast (div_left_inj' hb).mp e1
  have e2' : rightAt g n r (i,j)=rightAt g n r (i',j') := by exact_mod_cast (div_left_inj' hB).mp e2
  have ii : i=i' := (mul_right_inj' r.qpos.ne').mp (add_left_cancel e1')
  subst i'
  have jj := (mul_right_inj' (kNonzero g n r)).mp (add_left_cancel ((mul_right_inj' r.qpos.ne').mp (add_left_cancel e2')))
  exact Prod.ext rfl jj

theorem physicalTarget (c : Fin (n+2)→ℤ) : BinaryCoefficientLaw.target g c =
    ((left g n c:ℚ)/(g.b:ℚ)^(n+1),(right g n c:ℚ)/(g.B:ℚ)^(n+1)) := by
  apply Prod.ext
  · rw [left,ScalarCoefficientPlane.targetRational _ _ g.hb];field_simp [g.hb];rfl
  · rw [right,ScalarCoefficientPlane.targetRational _ _ g.hB];field_simp [g.hB];rfl

theorem support :
    Set.range (BinaryCoefficientLaw.target (n:=n) g) ∩ allowed g n r=Set.range (grid g n r) := by
  ext j
  have hb : (g.b:ℚ)^(n+1)≠0 := pow_ne_zero _ (Int.cast_ne_zero.mpr g.hb)
  have rel0 := (imageExact g n _ _).mp ⟨r.base,rfl,rfl⟩
  constructor
  · rintro ⟨⟨c,rfl⟩,i,hi⟩
    rw [physicalTarget] at hi
    have li : left g n c=leftAt g n r i := by exact_mod_cast (div_left_inj' hb).mp hi
    obtain ⟨v,hv⟩ := (imageExact g n _ _).mp ⟨c,rfl,rfl⟩
    obtain ⟨v₀,h₀⟩ := rel0
    rw [r.detEq,li] at hv
    rw [r.detEq] at h₀
    refine ⟨(i,v-v₀),?_⟩
    rw [physicalTarget];apply Prod.ext
    · change (leftAt g n r i:ℚ)/_=(left g n c:ℚ)/_;rw [li]
    · have ri : rightAt g n r (i,v-v₀)=right g n c := by
        change right g n r.base+r.q*(slopePower g n*i+r.k*(v-v₀))=_
        change right g n c=slopePower g n*(left g n r.base+r.q*i)+r.q*r.k*v at hv
        linear_combination h₀-hv
      change (rightAt g n r (i,v-v₀):ℚ)/_=(right g n c:ℚ)/_;rw [ri]
  · rintro ⟨⟨i,j⟩,rfl⟩
    obtain ⟨v,hv⟩ := rel0
    rw [r.detEq] at hv
    have rel : Rel (det g.a g.b g.A g.B) (rightAt g n r (i,j)) (slopePower g n*leftAt g n r i) := by
      refine ⟨v+j,?_⟩;rw [r.detEq]
      change right g n r.base+r.q*(slopePower g n*i+r.k*j)=slopePower g n*(left g n r.base+r.q*i)+r.q*r.k*(v+j)
      linear_combination hv
    obtain ⟨c,h,k⟩ := (imageExact g n _ _).mpr rel
    refine ⟨⟨c,?_⟩,i,rfl⟩
    rw [physicalTarget,h,k];rfl

end CoefficientPhaseLattice
#print axioms CoefficientPhaseLattice.support
#print axioms CoefficientPhaseLattice.injectiveGrid
