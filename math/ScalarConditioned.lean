module

public import ScalarCoefficientPlane
public import FibreReindex

@[expose] public section

/-! Astra 6.2. Conditional law of the actual divided evaluation at one
primitive point, on its full two-sided arithmetic progression. -/
noncomputable section
namespace ScalarConditioned
open FibreWeights ScalarCoefficientPlane GaussianFibres CoefficientLaw CoefficientFibres EvaluationPlane
open scoped Classical RealInnerProductSpace

structure Root where
  F : ℤ
  h : ℤ
  q : ℤ
  j₀ : ℤ
  x₀ : ℤ
  qpos : 0<q
  hn : h≠0
  unit : ∃u v : ℤ,u*q+v*h=1
  base : F+h*j₀=q*x₀

namespace Root
variable (r : Root)
def label (i : ℤ) := r.j₀+r.q*i
def value (i : ℤ) := r.x₀+r.h*i
def divide (j : ℤ) := (r.F+r.h*j)/r.q
def allowed : Set ℤ := {j | r.q∣r.F+r.h*j}

theorem exactLabel (i : ℤ) : r.F+r.h*r.label i=r.q*r.value i := by
  dsimp only [label,value];linear_combination r.base

theorem support : r.allowed=Set.range r.label := by
  ext j
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨u,v,bez⟩ := r.unit
    have link : r.q*(z-r.x₀)=r.h*(j-r.j₀) := by linear_combination r.base-hz
    obtain ⟨i,_,hi⟩ := PairGeometry.commonStep _ _ _ _ _ _ bez link
    exact ⟨i,by change r.j₀+r.q*i=j;linarith only [hi]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨r.value i,r.exactLabel i⟩

theorem labelInj : Function.Injective r.label := by
  intro i j eq;change r.j₀+r.q*i=r.j₀+r.q*j at eq
  exact (mul_right_inj' r.qpos.ne').mp (add_left_cancel eq)

theorem divideLabel (i : ℤ) : r.divide (r.label i)=r.value i := by
  rw [divide,r.exactLabel,Int.mul_ediv_cancel_left _ r.qpos.ne']

def gaussianWeight (s : ℝ) (i : ℤ) := gaussian (s*|((r.h:ℤ):ℝ)|/(r.q:ℝ)) ((r.value i:ℝ)-(r.F:ℝ)/(r.q:ℝ))

theorem gaussianLabel (s : ℝ) (sp : 0<s) (i : ℤ) : gaussian s (r.label i)=r.gaussianWeight s i := by
  have qr : (r.q:ℝ)≠0 := Int.cast_ne_zero.mpr r.qpos.ne'
  have hr : (r.h:ℝ)≠0 := Int.cast_ne_zero.mpr r.hn
  have eq : (r.F:ℝ)+(r.h:ℝ)*(r.label i:ℝ)=(r.q:ℝ)*(r.value i:ℝ) := by exact_mod_cast r.exactLabel i
  have coord : (r.value i:ℝ)-(r.F:ℝ)/(r.q:ℝ)=((r.h:ℝ)*(r.label i:ℝ))/(r.q:ℝ) := by field_simp [qr];linarith only [eq]
  unfold gaussianWeight gaussian
  rw [coord];congr 2
  rw [div_pow,div_pow,div_pow,div_pow,mul_pow,mul_pow,sq_abs]
  field_simp [qr,hr,sp.ne'] <;> ring

theorem conditionedLaw (n : ℕ) (a b u v : ℤ) (bp : 0<b) (prim : u*a+v*b=1) {σ : ℝ} (big : 1≤σ)
    (f : ℤ→ℝ) (bounded : ∀z,|f z|≤1) :
    let e := thetaError (σ/Real.sqrt ((a:ℝ)^2+(b:ℝ)^2))
    let s := σ*((b:ℝ)^(n+1)*‖row (n+2) ((a:ℝ)/b)‖)
    let F := fun j => f (r.divide j)
    e<1 →
    |conditioned (raw σ) (target n a b) r.allowed F|≤
      |mean (r.gaussianWeight s) (fun i => f (r.value i))|+
      ((1+e)^(n+1)/(1-e)^(n+1)-1)*mean (r.gaussianWeight s) (fun i => |f (r.value i)|) := by
  intro e s F fine
  let t := target n a b
  let B := lineWeight n a b σ
  let A := KernelSmoothing.scaleProduct σ (LinearCoefficientFibre.columns (n+1) (LinearCoefficientFibre.realLine a b))
  have σp := zero_lt_one.trans_le big
  have br : (0:ℝ)<b := Int.cast_pos.mpr bp
  have sp : 0<s := mul_pos σp (mul_pos (pow_pos br _) (norm_pos_iff.mpr (rowNonzero n ((a:ℝ)/b))))
  have ez : 0≤e := thetaErrorNonneg (div_pos σp (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos br))))
  have baseLo : 0<1-e := sub_pos.mpr fine
  have upper : 0<(1+e)^(n+1) := pow_pos (by linarith only [ez]) _
  have bounds := actualBounds n a b u v bp prim σp fine
  have sr : Summable (raw (k:=n+2) σ) := CoefficientLaw.summable big
  have rawz (c : Fin (n+2)→ℤ) : 0≤raw σ c := (Real.exp_pos _).le
  have bp' (j : ℤ) : 0<B j := by
    obtain ⟨c,hc⟩ := targetOnto n a b u v bp.ne' prim j
    let point : {c // t c=j} := ⟨c,hc⟩
    have pos := FibreWeights.positive (sr.subtype (fun c => t c=j)) (fun c => rawz c.val) (j:=point) (Real.exp_pos _)
    exact pos_of_mul_pos_right (pos.trans_le (bounds j).2) upper.le
  have Ap : 0<A := pos_of_mul_pos_left (bp' 0) (Real.exp_pos _).le
  have hit : r.j₀∈r.allowed := ⟨r.x₀,r.base⟩
  have tr := transfer t (raw σ) sr rawz B (fun j => (bp' j).le) (pow_pos baseLo _)
    (pow_le_pow_left₀ baseLo.le (by linarith only [ez]) _) (fun j => (bounds j).1) (fun j => (bounds j).2)
    r.allowed ⟨r.j₀,hit,bp' _⟩ F (fun j => bounded _)
  have identity (g : ℤ→ℝ) :
      mean (r.allowed.indicator B) (fun j => g (r.divide j))=mean (r.gaussianWeight s) (fun i => g (r.value i)) := by
    rw [r.support,FibreReindex.rangeMean r.label r.labelInj]
    simp_rw [r.divideLabel]
    have func : (fun i => B (r.label i))=(fun i => A*r.gaussianWeight s i) := by
      funext i;change A*gaussian s (r.label i)=_;rw [r.gaussianLabel s sp]
    rw [func,FibreReindex.scaleMean Ap.ne']
  change |conditioned (raw σ) t r.allowed F|≤|mean (r.allowed.indicator B) (fun j => f (r.divide j))|+
    ((1+e)^(n+1)/(1-e)^(n+1)-1)*mean (r.allowed.indicator B) (fun j => |f (r.divide j)|) at tr
  rwa [identity f,identity (fun j => |f j|)] at tr

end Root
end ScalarConditioned
#print axioms ScalarConditioned.Root.conditionedLaw
