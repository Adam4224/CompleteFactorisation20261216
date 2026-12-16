module

public import GaussianIntegralTail

@[expose] public section

/-! Astra 6.2. Removing smoothing on half-open intervals of the actual
discrete smooth-integer distribution, including atoms at either endpoint. -/
noncomputable section
namespace TiltedSandwich
open Real MeasureTheory Set Filter TiltedEuler TiltedFourier GaussianIntegralTail
open scoped Classical ENNReal BigOperators

def hit (a l r : ℝ) : ℝ := if a∈Ioc l r then 1 else 0
def mass (y : ℕ) (β l r : ℝ) := ∑'m : Smooth y,prob y β m*hit (Real.log m.val) l r
def smoothed (y : ℕ) (β d l r : ℝ) := ∫x in Ioc l r,density y β d x
def risk (d δ : ℝ) := Real.sqrt 2*Real.exp (-δ^2/(8*d))
def transition (d a l r : ℝ) := (∫x in Ioc l r,kernel d (a-x))/(2*Real.pi)

theorem riskNonneg (d δ : ℝ) : 0≤risk d δ := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

theorem transitionBounds {d : ℝ} (dp : 0<d) (a l r : ℝ) :
    0≤transition d a l r ∧ transition d a l r≤1 := by
  have pp : 0<2*Real.pi := by positivity
  have nn := fun x : ℝ => kernelPositive d (a-x)
  constructor
  · exact div_nonneg (integral_nonneg nn) pp.le
  · rw [transition,div_le_iff₀ pp,one_mul,←kernelTotal dp a]
    exact setIntegral_le_integral (kernelIntegrable dp a) (Filter.Eventually.of_forall nn)

theorem shrink {d δ : ℝ} (dp : 0<d) (dz : 0≤δ) (a l r : ℝ) :
    transition d a (l+δ) (r-δ)≤hit a l r+risk d δ := by
  by_cases inside : a∈Ioc l r
  · rw [hit,if_pos inside]
    linarith only [(transitionBounds dp a (l+δ) (r-δ)).2,riskNonneg d δ]
  rw [hit,if_neg inside,zero_add,transition,div_le_iff₀ (by positivity : 0<2*Real.pi)]
  have far (x : ℝ) (hx : x∈Ioc (l+δ) (r-δ)) : δ≤|a-x| := by
    rcases (lt_or_ge l a).symm with le|lt
    · apply le_trans _ (neg_le_abs (a-x));linarith only [le,hx.1]
    · have ar : r<a := lt_of_not_ge (fun hr => inside ⟨lt,hr⟩)
      apply le_trans _ (le_abs_self (a-x));linarith only [ar,hx.2]
  simpa only [risk,mul_comm (2*Real.pi)] using kernelTail dp dz a measurableSet_Ioc far

theorem enlarge {d δ : ℝ} (dp : 0<d) (dz : 0≤δ) (a l r : ℝ) :
    hit a l r≤transition d a (l-δ) (r+δ)+risk d δ := by
  by_cases inside : a∈Ioc l r
  · rw [hit,if_pos inside]
    let s := Ioc (l-δ) (r+δ)
    have far (x : ℝ) (hx : x∈sᶜ) : δ≤|a-x| := by
      rcases (lt_or_ge (l-δ) x).symm with le|lt
      · apply le_trans _ (le_abs_self (a-x));linarith only [le,inside.1]
      · have rx : r+δ<x := lt_of_not_ge (fun hr => hx ⟨lt,hr⟩)
        apply le_trans _ (neg_le_abs (a-x));linarith only [rx,inside.2]
    have tail := kernelTail dp dz a (MeasurableSet.compl (show MeasurableSet s from measurableSet_Ioc)) far
    have all := integral_add_compl (show MeasurableSet s from measurableSet_Ioc) (kernelIntegrable dp a)
    rw [kernelTotal dp] at all
    apply le_of_mul_le_mul_left (a:=2*Real.pi) _ (by positivity)
    dsimp only [transition,risk];rw [mul_one,mul_add,mul_comm (2*Real.pi) (_ / _),div_mul_cancel₀ _ (by positivity : (2:ℝ)*Real.pi≠0)]
    linarith only [tail,all]
  rw [hit,if_neg inside]
  exact add_nonneg (transitionBounds dp a (l-δ) (r+δ)).1 (riskNonneg d δ)

theorem localIdentity (y : ℕ) {β d : ℝ} (bp : 0<β) (dp : 0<d) (l r : ℝ) :
    HasSum (fun m : Smooth y => prob y β m*transition d (Real.log m.val) l r) (smoothed y β d l r) := by
  let μ := volume.restrict (Ioc l r)
  let K := Real.sqrt (Real.pi/d)
  let B := fun (m : Smooth y) (_ : ℝ) => prob y β m*K
  let H := fun (m : Smooth y) (x : ℝ) => prob y β m*kernel d (Real.log m.val-x)
  have kz : 0≤K := Real.sqrt_nonneg _
  have hi : Integrable (fun _ : ℝ => K) μ := integrableOn_const (by
    rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  have sumB (x : ℝ) : HasSum (fun m : Smooth y => B m x) K := by
    simpa only [one_mul] using (normalized y bp).mul_right K
  have cont (m : Smooth y) : Continuous (H m) := by dsimp only [H,kernel];simp only [div_eq_mul_inv];fun_prop
  have each (m : Smooth y) (x : ℝ) : ‖H m x‖≤B m x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nonnegative y bp _) (kernelPositive d _))]
    apply mul_le_mul_of_nonneg_left _ (nonnegative y bp _)
    apply mul_le_of_le_one_right kz
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have series (x : ℝ) : Summable (fun m : Smooth y => H m x) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (nonnegative y bp _) (kernelPositive d _))
      (fun m => (le_abs_self (H m x)).trans (each m x)) (sumB x).summable
  have inter := hasSum_integral_of_dominated_convergence (μ:=μ) B (fun m => (cont m).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall (each m)) (Filter.Eventually.of_forall (fun x => (sumB x).summable))
    (by rw [show (fun x : ℝ => ∑'m : Smooth y,B m x)=(fun _ : ℝ => K) from funext (fun x => (sumB x).tsum_eq)];exact hi) (Filter.Eventually.of_forall (fun x => (series x).hasSum))
  have scaled := inter.div_const (2*Real.pi)
  convert scaled using 1
  · funext m
    dsimp only [H,transition,μ]
    rw [integral_const_mul];ring
  · dsimp only [smoothed,density,H,μ]
    rw [integral_div]

theorem sandwich (y : ℕ) {β d δ : ℝ} (bp : 0<β) (dp : 0<d) (dz : 0≤δ) (l r : ℝ) :
    smoothed y β d (l+δ) (r-δ)-risk d δ≤mass y β l r ∧
      mass y β l r≤smoothed y β d (l-δ) (r+δ)+risk d δ := by
  let h := fun m : Smooth y => prob y β m*hit (Real.log m.val) l r
  have bound (m : Smooth y) : 0≤h m ∧ h m≤prob y β m := by
    dsimp only [h,hit];split_ifs <;> simp [nonnegative y bp m]
  have H := Summable.of_nonneg_of_le (fun m => (bound m).1) (fun m => (bound m).2) (normalized y bp).summable
  have err := (normalized y bp).mul_right (risk d δ)
  rw [one_mul] at err
  have s := localIdentity y bp dp (l+δ) (r-δ)
  have e := localIdentity y bp dp (l-δ) (r+δ)
  have first := hasSum_le (a₁:=smoothed y β d (l+δ) (r-δ)) (a₂:=(∑'m,h m)+risk d δ)
    (fun m => by simpa only [h,mul_add] using mul_le_mul_of_nonneg_left (shrink dp dz (Real.log m.val) l r) (nonnegative y bp m)) s (H.hasSum.add err)
  have last := hasSum_le (a₁:=∑'m,h m) (a₂:=smoothed y β d (l-δ) (r+δ)+risk d δ)
    (fun m => by simpa only [h,mul_add] using mul_le_mul_of_nonneg_left (enlarge dp dz (Real.log m.val) l r) (nonnegative y bp m)) H.hasSum (e.add err)
  exact ⟨sub_le_iff_le_add.mpr first,last⟩

end TiltedSandwich
#print axioms TiltedSandwich.localIdentity
#print axioms TiltedSandwich.sandwich
