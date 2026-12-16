module

public import ScalarConditioned
public import CoefficientRectangles
public import GaussianProxyMoment

@[expose] public section

/-! Astra 6.2. The exceptional content and endpoint mass under the
original root-conditioned coefficient law at an individual point. -/
noncomputable section
namespace PhysicalScalarException
open GaussianContent GaussianProxyMoment GaussianSlice GaussianFibres ScalarConditioned CoefficientRectangles FibreWeights
open scoped Classical

def flip (h : ℤ) (hn : h≠0) : ℤ ≃ ℤ where
  toFun i := orientation h*i
  invFun i := orientation h*i
  left_inv i := by change orientation h*(orientation h*i)=i;rw [←mul_assoc,(orient h hn).1,one_mul]
  right_inv i := by change orientation h*(orientation h*i)=i;rw [←mul_assoc,(orient h hn).1,one_mul]

def event (h z U : ℕ) (x X : ℝ) (v : ℤ) : Prop :=
  U<v.natAbs.gcd (DeterminantExceptions.modulus z h) ∨ |(v:ℝ)|≤x ∨ X < |(v:ℝ)|

def test (h z U : ℕ) (x X : ℝ) (v : ℤ) : ℝ := if event h z U x X v then 1 else 0

variable (r : Root)
def width (s : ℝ) := s*|(r.h:ℝ)|/(r.q:ℝ)

theorem orientValue (i : ℤ) : r.value (flip r.h r.hn i)=GaussianContent.value r.x₀ r.h.natAbs i := by
  change r.x₀+r.h*(orientation r.h*i)=r.x₀+(r.h.natAbs:ℤ)*i
  rw [←mul_assoc,(orient r.h r.hn).2]

theorem model (s : ℝ) (z U : ℕ) (x X : ℝ) :
    mean (r.gaussianWeight s) (fun i => test r.h.natAbs z U x X (r.value i))=
      prob r.x₀ r.h.natAbs (width r s) ((r.F:ℝ)/r.q) (abnormal r.x₀ r.h.natAbs z U x X) := by
  let m := r.h.natAbs
  let T := width r s
  let C := (r.F:ℝ)/r.q
  let E := flip r.h r.hn
  let A := abnormal r.x₀ m z U x X
  let w := GaussianContent.w r.x₀ m T C
  have weightEq (i : ℤ) : r.gaussianWeight s (E i)=w i := by
    change gaussian T ((r.value (flip r.h r.hn i):ℝ)-C)=_
    rw [orientValue]
    change gaussian T (((r.x₀+(r.h.natAbs:ℤ)*i:ℤ):ℝ)-C)=gaussian T ((r.x₀:ℝ)+(r.h.natAbs:ℝ)*i-C)
    push_cast;rw [Nat.cast_natAbs,Int.cast_abs]
  have mem (i : ℤ) : i∈A ↔ event m z U x X (GaussianContent.value r.x₀ m i) := by
    simp only [A,abnormal,low,high,event,Set.mem_union,Set.mem_setOf_eq,or_assoc]
  have push (i : ℤ) : r.gaussianWeight s (E i)*test m z U x X (r.value (E i))=A.indicator w i := by
    rw [weightEq,orientValue]
    change w i * (if event m z U x X (GaussianContent.value r.x₀ m i) then 1 else 0) = _
    by_cases hh : i∈A
    · rw [if_pos ((mem i).mp hh), Set.indicator_of_mem hh, mul_one]
    · rw [if_neg (mt (mem i).mpr hh), Set.indicator_of_notMem hh, mul_zero]
  unfold mean prob
  rw [←E.tsum_eq (fun i => r.gaussianWeight s i*test m z U x X (r.value i)),←E.tsum_eq (r.gaussianWeight s)]
  rw [tsum_congr push,tsum_congr weightEq,tsum_subtype]

theorem badMass (n : ℕ) (a b u v : ℤ) (bp : 0<b) (prim : u*a+v*b=1) {σ : ℝ} (big : 1≤σ)
    (z U : ℕ) (up : 0<U) (R x X t : ℝ) (rz : 0≤R) (xz : 0≤x) (tp : 0<t) (t1 : t<1) :
    let e := thetaError (σ/Real.sqrt ((a:ℝ)^2+(b:ℝ)^2))
    let s := σ*((b:ℝ)^(n+1)*‖EvaluationPlane.row (n+2) ((a:ℝ)/b)‖)
    let T := width r s
    let h := r.h.natAbs
    let c := (r.F:ℝ)/r.q
    e<1 → thetaError (T/h)≤1/2 → |c|+R*T≤X →
    |conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n a b) r.allowed
      (fun j => test h z U x X (r.divide j))| ≤
      ((1+e)^(n+1)/(1-e)^(n+1))*
       ((4*((U:ℝ)^(-t)*SmoothEuler.euler z (-1+t)+2*((U:ℝ)*z)*((h:ℝ)/T))+
      2*((h:ℝ)/T+2*x/T))+8*tail R) := by
  intro e s T h c fine flat cover
  let f := test h z U x X
  have bound (j : ℤ) : |f j|≤1 := by dsimp only [f,test];split <;> norm_num
  have pos (j : ℤ) : 0≤f j := by dsimp only [f,test];split <;> norm_num
  have σp := zero_lt_one.trans_le big
  have br : 0<(b:ℝ) := Int.cast_pos.mpr bp
  have sp : 0<s := mul_pos σp (mul_pos (pow_pos br _) (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have Tpos : 0<T := div_pos (mul_pos sp (abs_pos.mpr (Int.cast_ne_zero.mpr r.hn))) (Int.cast_pos.mpr r.qpos)
  have zpos : 0≤e := thetaErrorNonneg (div_pos σp (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos br))))
  have price : 0≤(1+e)^(n+1)/(1-e)^(n+1) :=
    div_nonneg (pow_nonneg (by linarith only [zpos]) _) (pow_pos (sub_pos.mpr fine) _).le
  have ref := model r s z U x X
  let m := prob r.x₀ h T c (abnormal r.x₀ h z U x X)
  change mean (r.gaussianWeight s) (fun i => f (r.value i))=m at ref
  have mz : 0≤m := div_nonneg (tsum_nonneg (fun _ => (Real.exp_pos _).le)) (tsum_nonneg (fun _ => (Real.exp_pos _).le))
  have law := r.conditionedLaw n a b u v bp prim big f bound fine
  have absTest (i : ℤ) : |f (r.value i)| = f (r.value i) := abs_of_nonneg (pos _)
  change _ ≤ |mean (r.gaussianWeight s) (fun i => f (r.value i))| +
    ((1+e)^(n+1)/(1-e)^(n+1)-1) * mean (r.gaussianWeight s) (fun i => |f (r.value i)|) at law
  simp only [absTest, ref, abs_of_nonneg mz] at law
  have bd := GaussianProxyMoment.badMass r.x₀ h z U (Int.natAbs_pos.mpr r.hn) up T c R x X Tpos rz xz flat cover tp t1
  apply law.trans
  apply (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left bd price)
  ring

end PhysicalScalarException
#print axioms PhysicalScalarException.badMass
