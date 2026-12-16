module

public import BitGenusThetaConic

@[expose] public section

/-! Two more evaluations supplement the five branch evaluations
on the even subspace. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]

theorem extra_test {n : ℕ} (W : Submodule K (X → K)) (x : Fin n → X)
    (h : Function.Surjective (tests W x)) {f : X → K} (m : f ∈ W)
    (z : ∀ i, f (x i) = 0) (a : X) (v : f a ≠ 0) :
    Function.Surjective (tests W (Fin.cons a x)) := by
  intro y
  obtain ⟨g,hg⟩ := h (fun i => y i.succ)
  let c := (y 0 - g.val a) / f a
  refine ⟨g + c • (⟨f,m⟩ : W),?_⟩
  funext i
  cases i using Fin.cases with
  | zero =>
    change g.val ((Fin.cons a x : Fin (n+1) → X) 0) + c * f ((Fin.cons a x : Fin (n+1) → X) 0) = _
    rw [Fin.cons_zero,show c * f a = _ from div_mul_cancel₀ _ v,add_sub_cancel]
  | succ j =>
    change g.val ((Fin.cons a x : Fin (n+1) → X) j.succ) + c * f ((Fin.cons a x : Fin (n+1) → X) j.succ) = _
    rw [Fin.cons_succ,z,mul_zero,add_zero]
    exact congrFun hg j

omit [Field k] in
theorem Net.unique_seventh {q : X → Option k} (N : Net q K)
    {W : Submodule K (X → K)} (dim : Module.Finite K W ∧ finrank K W ≤ 7)
    (sub : N.E ≤ W) (x : Fin 5 → X) (inj : Function.Injective (q ∘ x))
    {a b : X} {f g : X → K} (fm : f ∈ W) (gm : g ∈ W)
    (fz : ∀ i, f (x i) = 0) (gz : ∀ i, g (x i) = 0)
    (fa : f a = 0) (ga : g a ≠ 0) (fb : f b ≠ 0)
    {u : X → K} (um : u ∈ W) (uz : ∀ i, u (x i) = 0) (ua : u a = 0) :
    ∃ c : K, ∀ t, u t = c * f t := by
  let := dim.1
  have h : Function.Surjective (tests W x) := by
    intro y
    obtain ⟨v,hv⟩ := N.five_tests x inj y
    exact ⟨⟨v.val,sub v.property⟩,hv⟩
  have six := extra_test W x h gm gz a ga
  have seven := extra_test W _ six fm (Fin.cases fa (fun i => by simpa using fz i)) b fb
  let c := u b / f b
  have e : u - c • f = 0 := by
    refine tests_zero W dim.2 _ seven (W.sub_mem um (W.smul_mem _ fm)) ?_
    intro i
    cases i using Fin.cases with
    | zero => simp [c,div_mul_cancel₀ _ fb]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [ua,fa]
      | succ l => simp [uz,fz]
  exact ⟨c,fun t => congrFun (sub_eq_zero.mp e) t⟩

end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Net.unique_seventh
