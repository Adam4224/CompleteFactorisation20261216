module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Astra 6.2. Bounded extended Euclid for the literal reversed sequence.
The first remainder below the row count gives the denominator. -/
noncomputable section
namespace SparseForwardEuclid
open Polynomial
open scoped Classical Polynomial

variable {F : Type*} [Field F]

structure Row (F : Type*) [Field F] where
  rem : F[X]
  num : F[X]
  den : F[X]

def step (x y : Row F) : Row F :=
  let q := x.rem/y.rem
  ⟨x.rem%y.rem,x.num-q*y.num,x.den-q*y.den⟩

def run (m : ℕ) : ℕ → Row F → Row F → Option (Row F)
  | 0, _, y => if y.rem.natDegree<m then some y else none
  | f+1,x,y=> if y.rem.natDegree<m then some y else run m f y (step x y)

def init₀ (m : ℕ) : Row F := ⟨X^(2*m),-1,0⟩

def init₁ (P : F[X]) : Row F := ⟨P,0,1⟩

def search (m : ℕ) (P : F[X]) : Option (Row F) :=
  run m (2*m) (init₀ m) (init₁ P)

def unitCross (x y : Row F) : F[X] := x.num*y.den-y.num*x.den

private structure Valid (m : ℕ) (P : F[X]) (x y : Row F) : Prop where
  xeq : x.rem=x.den*P-x.num*X^(2*m)
  yeq : y.rem=y.den*P-y.num*X^(2*m)
  determinant : IsUnit (unitCross x y)
  xnz : x.rem≠0
  less : y.rem.degree<x.rem.degree
  prevSize : x.rem.natDegree≤2*m
  ynz : y.den≠0
  newSize : y.den.natDegree=2*m-x.rem.natDegree
  grows : x.den=0 ∨ x.den.natDegree<y.den.natDegree

private theorem valid_step {m : ℕ} {P : F[X]} {x y : Row F} (h : Valid m P x y)
    (pos : 0<m) (above : m≤y.rem.natDegree) :
    Valid m P y (step x y) ∧ (step x y).rem.natDegree<y.rem.natDegree := by
  have older : 0<y.rem.natDegree := pos.trans_le above
  have yrem : y.rem≠0 := fun z=>by rw [z,natDegree_zero] at older; omega
  let q := x.rem/y.rem
  have qnz : q≠0 := fun z=>(not_lt_of_gt h.less) ((Polynomial.div_eq_zero_iff yrem).mp z)
  have qsize : y.rem.natDegree+q.natDegree=x.rem.natDegree := by
    have hh := degree_add_div yrem (le_of_lt h.less)
    rw [degree_eq_natDegree yrem,degree_eq_natDegree qnz,degree_eq_natDegree h.xnz] at hh
    exact_mod_cast hh
  have short : y.rem.natDegree<x.rem.natDegree := by
    have hh := h.less
    rw [degree_eq_natDegree yrem,degree_eq_natDegree h.xnz] at hh
    exact_mod_cast hh
  have product : (q*y.den).natDegree=q.natDegree+y.den.natDegree := natDegree_mul qnz h.ynz
  have grows : y.den.natDegree<(q*y.den).natDegree := by omega
  have nextSize : (step x y).den.natDegree=(q*y.den).natDegree := by
    change (x.den-q*y.den).natDegree=(q*y.den).natDegree
    rcases h.grows with eq|smaller
    · simp [eq]
    · exact natDegree_sub_eq_right_of_natDegree_lt (smaller.trans grows)
  have nextNe : (step x y).den≠0 := by
    intro z
    rw [z,natDegree_zero] at nextSize
    omega
  have rem_eq : x.rem%y.rem=x.rem-q*y.rem := by
    have tmp := EuclideanDomain.div_add_mod x.rem y.rem
    exact eq_sub_of_add_eq (by simpa only [q,add_comm,mul_comm] using tmp)
  have remDeg : (step x y).rem.degree<y.rem.degree := EuclideanDomain.mod_lt _ yrem
  have smaller : (step x y).rem.natDegree<y.rem.natDegree := by
    by_cases z : (step x y).rem=0
    · rwa [z,natDegree_zero]
    · rw [degree_eq_natDegree z,degree_eq_natDegree yrem] at remDeg
      exact_mod_cast remDeg
  refine ⟨⟨h.yeq,?_,?_,yrem,remDeg,short.le.trans h.prevSize,nextNe,?_,Or.inr (grows.trans_eq nextSize.symm)⟩,smaller⟩
  · change x.rem%y.rem=(x.den-q*y.den)*P-(x.num-q*y.num)*X^(2*m)
    rw [rem_eq,h.xeq,h.yeq]
    ring
  · have eq : unitCross y (step x y) = -unitCross x y := by
      change y.num*(x.den-q*y.den)-(x.num-q*y.num)*y.den=-(x.num*y.den-y.num*x.den)
      ring
    rw [eq]
    exact h.determinant.neg
  · have old := h.newSize
    rw [nextSize,product,old]
    have bound := h.prevSize
    omega

private theorem good_start (m : ℕ) (P : F[X]) (less : P.natDegree<2*m) :
    Valid m P (init₀ m) (init₁ P) := by
  refine ⟨by simp [init₀],by simp [init₁],by simp [unitCross,init₀,init₁],
    pow_ne_zero _ X_ne_zero,?_,by simp [init₀],
    one_ne_zero,by simp [init₀,init₁],Or.inl rfl⟩
  change P.degree<(X^(2*m):F[X]).degree
  rw [degree_X_pow]
  exact (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr less))

private theorem coprime {x y : Row F} (h : IsUnit (unitCross x y)) :
    IsCoprime y.den y.num := by
  obtain ⟨z,hz⟩ := h
  refine ⟨(↑z⁻¹ : F[X])*x.num,-(↑z⁻¹:F[X])*x.den,?_⟩
  calc
    _ = (↑z⁻¹ : F[X])*unitCross x y := by unfold unitCross; ring
    _ = 1 := by rw [←hz]; exact z.inv_mul

structure Stopped (m : ℕ) (P : F[X]) (o : Row F) : Prop where
  equation : o.rem=o.den*P-o.num*X^(2*m)
  remSmall : o.rem.natDegree<m
  denSmall : o.den.natDegree≤m
  denNonzero : o.den≠0
  numeratorCoprime : IsCoprime o.den o.num

private theorem stopped_now {m : ℕ} {P : F[X]} {x y : Row F} (h : Valid m P x y)
    (old : m≤x.rem.natDegree) (stop : y.rem.natDegree<m) : Stopped m P y :=
  ⟨h.yeq,stop,by rw [h.newSize]; omega,h.ynz,coprime h.determinant⟩

private theorem bounded (m fuel : ℕ) (P : F[X]) (x y : Row F)
    (pos : 0<m) (hv : Valid m P x y) (old : m≤x.rem.natDegree) (room : y.rem.natDegree≤fuel) :
    ∃ out,run m fuel x y=some out ∧ Stopped m P out := by
  induction fuel generalizing x y with
  | zero =>
    have low : y.rem.natDegree<m := by omega
    exact ⟨y,by simp only [run,if_pos low],stopped_now hv old low⟩
  | succ fuel ih =>
    by_cases low : y.rem.natDegree<m
    · exact ⟨y,by simp only [run,if_pos low],stopped_now hv old low⟩
    · have high : m≤y.rem.natDegree := by omega
      obtain ⟨next,smaller⟩ := valid_step hv pos high
      have enough : (step x y).rem.natDegree≤fuel := by omega
      obtain ⟨out,hit,stopped⟩ := ih y (step x y) next high enough
      exact ⟨out,by simpa only [run,if_neg low] using hit,stopped⟩

theorem returns (m : ℕ) (P : F[X]) (pos : 0<m) (hP : P.natDegree<2*m) :
    ∃ out,search m P=some out ∧ Stopped m P out := by
  unfold search
  apply bounded m (2*m) P (init₀ m) (init₁ P) pos (good_start m P hP)
  · simp only [init₀,natDegree_X_pow]
    omega
  · exact hP.le

/-- Number of coefficient positions touched per quotient, before
multiplication by the fixed (O(M)) row width. Arithmetically this
charges one position for each quotient degree, including the constant. -/
def quotientCharges (m : ℕ) : ℕ → Row F → Row F → List ℕ
  | 0,_,_ => []
  | fuel+1,x,y =>
    if y.rem.natDegree<m then [] else
      ((x.rem/y.rem).natDegree+1)::quotientCharges m fuel y (step x y)

private theorem charges_bound {m fuel : ℕ} {P : F[X]} {x y : Row F} (pos : 0<m)
    (h : Valid m P x y) : (quotientCharges m fuel x y).sum≤2*(x.rem.natDegree-m) := by
  induction fuel generalizing x y with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    by_cases stop : y.rem.natDegree<m
    · simp only [quotientCharges,if_pos stop,List.sum_nil,Nat.zero_le]
    · have hi : m≤y.rem.natDegree := Nat.le_of_not_gt stop
      obtain ⟨next,_⟩ := valid_step h pos hi
      have ynz : y.rem≠0 := fun z=>by rw [z,natDegree_zero] at hi; omega
      have qnz : x.rem/y.rem≠0 := fun z=>(not_lt_of_gt h.less) ((Polynomial.div_eq_zero_iff ynz).mp z)
      have deg : y.rem.natDegree+(x.rem/y.rem).natDegree=x.rem.natDegree := by
        have hh := degree_add_div ynz (le_of_lt h.less)
        rw [degree_eq_natDegree ynz,degree_eq_natDegree qnz,degree_eq_natDegree h.xnz] at hh
        exact_mod_cast hh
      have strict : y.rem.natDegree<x.rem.natDegree := by
        have hh := h.less
        rw [degree_eq_natDegree ynz,degree_eq_natDegree h.xnz] at hh
        exact_mod_cast hh
      have tail := ih next
      simp only [quotientCharges,if_neg stop,List.sum_cons]
      omega

theorem search_charges (m : ℕ) (P : F[X]) (pos : 0<m) (less : P.natDegree<2*m) :
    (quotientCharges m (2*m) (init₀ m) (init₁ P)).sum≤2*m := by
  have bound := charges_bound (fuel:=2*m) pos (good_start m P less)
  simp only [init₀,natDegree_X_pow] at bound ⊢
  omega

end SparseForwardEuclid
#print axioms SparseForwardEuclid.returns
#print axioms SparseForwardEuclid.search_charges
