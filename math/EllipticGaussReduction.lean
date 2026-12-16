module

public import EllipticReducedKronecker

@[expose] public section

/-! Astra 6.2. Integral proper changes of binary quadratic forms and the
canonical reduced representative used by the finite Kronecker sum. -/

namespace EllipticGaussReduction
open EllipticReducedKronecker
set_option maxHeartbeats 3500000

@[ext] structure Basis where
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ
  det : x*v-y*u=1

def identity : Basis := ⟨1,0,0,1,by decide⟩

def quarter (B : Basis) : Basis :=
  ⟨B.u,B.v,-B.x,-B.y,by linear_combination B.det⟩

def shear (B : Basis) (k : ℤ) : Basis :=
  ⟨B.x,B.y,B.u+k*B.x,B.v+k*B.y,by linear_combination B.det⟩

def inverse (B : Basis) : Basis :=
  ⟨B.v,-B.y,-B.u,B.x,by linear_combination B.det⟩

def value (q : Form) (x y : ℤ) : ℤ :=
  q.1*x^2+q.2.1*x*y+q.2.2*y^2

def cross (q : Form) (B : Basis) : ℤ :=
  2*q.1*B.x*B.u+q.2.1*(B.x*B.v+B.y*B.u)+2*q.2.2*B.y*B.v

def changeForm (q : Form) (B : Basis) : Form :=
  (value q B.x B.y,cross q B,value q B.u B.v)

theorem valueChange (q : Form) (B : Basis) (s t : ℤ) :
    value (changeForm q B) s t=value q (B.x*s+B.u*t) (B.y*s+B.v*t) := by
  unfold changeForm value cross
  dsimp
  ring

theorem discChange (q : Form) (B : Basis) : disc (changeForm q B)=disc q := by
  calc
    _ = disc q*(B.x*B.v-B.y*B.u)^2 := by unfold disc changeForm value cross; dsimp; ring
    _ = _ := by rw [B.det,one_pow,mul_one]

theorem crossShear (q : Form) (B : Basis) (k : ℤ) :
    cross q (shear B k)=cross q B+2*(value q B.x B.y)*k := by
  unfold cross shear value
  dsimp
  ring

theorem valueNeg (q : Form) (x y : ℤ) : value q (-x) (-y)=value q x y := by
  unfold value
  ring

theorem crossQuarter (q : Form) (B : Basis) :
    cross q (quarter B)= -cross q B := by
  unfold cross quarter
  dsimp
  ring

theorem first_nonzero (B : Basis) : B.x≠0 ∨ B.y≠0 := by
  by_contra! h
  have d := B.det
  rw [h.1,h.2,zero_mul,zero_mul,sub_zero] at d
  omega

theorem second_nonzero (B : Basis) : B.u≠0 ∨ B.v≠0 :=
  first_nonzero (quarter B)

theorem value_pos {q : Form} (a0 : 0<q.1) (d0 : disc q<0) {x y : ℤ}
    (nz : x≠0 ∨ y≠0) : 0<value q x y := by
  by_cases y0 : y=0
  · subst y
    have x0 := nz.resolve_right (by simp)
    have h : 0<x^2 := sq_pos_of_ne_zero x0
    simp only [value,pow_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
    exact mul_pos a0 h
  · have sy : 0<y^2 := sq_pos_of_ne_zero y0
    have py : 0< -(disc q)*y^2 := mul_pos (neg_pos.mpr d0) sy
    have identity : 4*q.1*value q x y=(2*q.1*x+q.2.1*y)^2-disc q*y^2 := by
      unfold value disc
      ring
    have p : 0<4*q.1*value q x y := by
      rw [identity]
      linarith only [sq_nonneg (2*q.1*x+q.2.1*y),py]
    exact pos_of_mul_pos_right p (by omega)

/-- First coefficients can be minimized on genuine determinant-one bases. -/
theorem minimal (q : Form) (a0 : 0<q.1) (d0 : disc q<0) :
    ∃ B : Basis,∀ C : Basis,value q B.x B.y≤value q C.x C.y := by
  classical
  let good (n : ℕ) := ∃ B : Basis,(value q B.x B.y).natAbs=n
  have ex : ∃ n,good n := ⟨_,identity,rfl⟩
  obtain ⟨B,b⟩ := Nat.find_spec ex
  refine ⟨B,?_⟩
  intro C
  have nal := Nat.find_min' ex (show good (value q C.x C.y).natAbs from ⟨C,rfl⟩)
  have pos (U : Basis) := (value_pos a0 d0 (first_nonzero U)).le
  have e (U : Basis) : ((value q U.x U.y).natAbs:ℤ)=value q U.x U.y := by
    rw [Int.natCast_natAbs,abs_of_nonneg (pos U)]
  have mz : ((Nat.find ex:ℕ):ℤ)≤((value q C.x C.y).natAbs:ℤ) := by exact_mod_cast nal
  rwa [←b,e,e] at mz

private theorem shearToRange (a b : ℤ) (a0 : 0<a) :
    ∃ k : ℤ,-a<b+2*a*k ∧ b+2*a*k≤a := by
  let u := b+a-1
  let k := -(u/(2*a))
  have p : 0<2*a := by omega
  have lo := Int.emod_nonneg u (show 2*a≠0 by omega)
  have hi := Int.emod_lt_of_pos u p
  have decomp := Int.emod_add_mul_ediv u (2*a)
  have value : b+2*a*k=u%(2*a)-a+1 := by
    dsimp [k,u] at *
    nlinarith only [decomp]
  refine ⟨k,?_⟩
  rw [value]
  constructor <;> omega

theorem existence (q : Form) (a0 : 0<q.1) (d0 : disc q<0) :
    ∃ B : Basis,changeForm q B∈finiteForms (disc q) := by
  obtain ⟨B,hB⟩ := minimal q a0 d0
  have pos := value_pos a0 d0 (first_nonzero B)
  obtain ⟨k,low,high⟩ := shearToRange (value q B.x B.y) (cross q B) pos
  let C := shear B k
  let a := value q C.x C.y
  let b := cross q C
  let c := value q C.u C.v
  have da : a=value q B.x B.y := rfl
  have ap : 0<a := by rwa [da]
  have ac : a≤c := hB (quarter C)
  have bl : -a<b := by simpa only [da,b,C,crossShear] using low
  have bh : b≤a := by simpa only [da,b,C,crossShear] using high
  have db : |b|≤a := abs_le.mpr ⟨bl.le,bh⟩
  by_cases sw : a=c ∧ b<0
  · refine ⟨quarter C,membership.mpr ?_⟩
    change disc (changeForm q (quarter C))=disc q ∧ 0<c ∧ c≤value q (-C.x) (-C.y) ∧
      |cross q (quarter C)|≤c ∧
      (|cross q (quarter C)|=c ∨ c=value q (-C.x) (-C.y) → 0≤cross q (quarter C))
    rw [valueNeg,discChange,crossQuarter,abs_neg]
    change disc q=disc q ∧ 0<c ∧ c≤a ∧ |b|≤c ∧ (|b|=c ∨ c=a → 0≤ -b)
    rw [←sw.1]
    exact ⟨rfl,ap,le_rfl,db,fun _=>neg_nonneg.mpr sw.2.le⟩
  · refine ⟨C,membership.mpr ?_⟩
    change disc (changeForm q C)=disc q ∧ 0<a ∧ a≤c ∧ |b|≤a ∧ (|b|=a ∨ a=c → 0≤b)
    refine ⟨discChange _ _,ap,ac,db,?_⟩
    rintro (equal|wall)
    · by_contra h
      rw [abs_of_neg (lt_of_not_ge h)] at equal
      omega
    · exact le_of_not_gt (fun h=>sw ⟨wall,h⟩)

end EllipticGaussReduction

#print axioms EllipticGaussReduction.existence
