module

public import BitGenusThetaSecants

@[expose] public section

/-! Projection from a non-branch orbit. A double secant through the
centre supplies the denominator and removes the base orbit. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K X : Type} [Field K]

private theorem four_eval (W : Submodule K (X → K)) [Module.Finite K W]
    (dim : finrank K W ≤ 3) {a b : X} (free : ∃ f ∈ W, f a ≠ 0)
    {d : X → K} (hd : d ∈ W) (da : d a = 0) (db : d b ≠ 0)
    {f g : X → K} (hf : f ∈ W) (hg : g ∈ W)
    (fa : f a = 0) (ga : g a = 0) (fb : f b = 0) (gb : g b = 0)
    (nf : f ≠ 0) (z : X) (fz : f z = 0) : g z = 0 := by
  by_contra gz
  obtain ⟨u,hu,ua⟩ := free
  let P : Fin 4 → W := ![⟨u,hu⟩,⟨d,hd⟩,⟨g,hg⟩,⟨f,hf⟩]
  have ind : LinearIndependent K P := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    rw [Fin.sum_univ_four] at hc
    have h (x : X) : c 0 * u x + c 1 * d x + c 2 * g x + c 3 * f x = 0 :=
      congrArg (fun v : W => v.val x) hc
    have c0 : c 0 = 0 := by simpa [da,ga,fa,ua] using h a
    have c1 : c 1 = 0 := by simpa [c0,gb,fb,db] using h b
    have c2 : c 2 = 0 := by simpa [c0,c1,fz,gz] using h z
    obtain ⟨w,hw⟩ := Function.ne_iff.mp nf
    change f w ≠ 0 at hw
    have c3 : c 3 = 0 := by simpa [c0,c1,c2,hw] using h w
    intro i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  have e := ind.fintype_card_le_finrank
  rw [Fintype.card_fin] at e
  omega

theorem secant_kernel (W : Submodule K (X → K)) [Module.Finite K W]
    (dim : finrank K W ≤ 3) {a b : X} (free : ∃ f ∈ W, f a ≠ 0)
    {d : X → K} (hd : d ∈ W) (da : d a = 0) (db : d b ≠ 0)
    {f g : X → K} (hf : f ∈ W) (hg : g ∈ W)
    (fa : f a = 0) (ga : g a = 0) (fb : f b = 0) (gb : g b = 0)
    (nf : f ≠ 0) (ng : g ≠ 0) (z : X) : f z = 0 ↔ g z = 0 := by
  exact ⟨four_eval W dim free hd da db hf hg fa ga fb gb nf z,
    four_eval W dim free hd da db hg hf ga fa gb fb ng z⟩

namespace Theta
variable {G : Type} [AddCommGroup G] (T : Theta G)

def project (m d : X → K) (x : X) : Option K :=
  if d x = 0 then none else some (m x / d x)

theorem project_fibers (W : Submodule K (T.S → K)) [Module.Finite K W]
    (dim : finrank K W ≤ 3) (a b : T.S) (ha : a ≠ T.flip a) (hb : ¬ T.orbit a b)
    (free : ∃ f ∈ W, f a ≠ 0) (s : G → T.S → K) (mem : ∀ t, s t ∈ W)
    (zeros : ∀ t (z : T.S), s t z = 0 ↔ z.val + t ∈ T.S ∨ z.val - t ∈ T.S)
    (x z : T.S) :
    project (s (T.sum (a,b))) (s (T.sum (a,a))) z =
      project (s (T.sum (a,b))) (s (T.sum (a,a))) x ↔ T.orbit x z := by
  let d := s (T.sum (a,a))
  let m := s (T.sum (a,b))
  have dz (y : T.S) : d y = 0 ↔ T.orbit a y :=
    (zeros _ _).trans ((T.secant a a y ha).trans (by simp))
  have mz (y : T.S) : m y = 0 ↔ T.orbit a y ∨ T.orbit b y :=
    (zeros _ _).trans (T.secant a b y (fun e => hb (.inr e)))
  change project m d z = project m d x ↔ _
  by_cases dx : d x = 0
  · have ax := (dz x).mp dx
    simp only [project,ite_eq_left dx]
    split
    · rename_i ez
      exact iff_of_true rfl (T.orbit_trans (T.orbit_symm ax) ((dz _).mp ez))
    · rename_i ez
      exact iff_of_false (by simp) (fun h => ez ((dz _).mpr (T.orbit_trans ax h)))
  have ax := mt (dz x).mpr dx
  by_cases ez : d z = 0
  · simp only [project,ite_eq_left ez,ite_eq_right dx]
    exact iff_of_false (by simp) (fun h => ax (T.orbit_trans ((dz z).mp ez) (T.orbit_symm h)))
  have az := mt (dz z).mpr ez
  let f := m - (m x / d x) • d
  let g := s (T.sum (a,x))
  have gz (y : T.S) : g y = 0 ↔ T.orbit a y ∨ T.orbit x y :=
    (zeros _ _).trans (T.secant a x y (fun e => ax (.inr e)))
  have fe (y : T.S) : f y = m y - m x / d x * d y := rfl
  have da : d a = 0 := (dz _).mpr (.inl rfl)
  have fa : f a = 0 := by rw [fe,da,(mz a).mpr (.inl (.inl rfl)),mul_zero,sub_zero]
  have fx : f x = 0 := by rw [fe,div_mul_cancel₀ _ dx,sub_self]
  have nf : f ≠ 0 := by
    intro e
    have q : f b = 0 := congrFun e b
    rw [fe,(mz _).mpr (.inr (.inl rfl)),zero_sub,neg_eq_zero,mul_eq_zero] at q
    have r := q.resolve_right (mt (dz b).mp hb)
    obtain ⟨y,u,v⟩ := T.outside a b
    have h : f y = 0 := congrFun e y
    rw [fe,r,zero_mul,sub_zero] at h
    exact ((mz y).mp h).elim u v
  have ng : g ≠ 0 := by
    obtain ⟨y,u,v⟩ := T.outside a x
    exact fun e => ((gz y).mp (congrFun e y)).elim u v
  have key := secant_kernel W dim free (mem _) da dx
    (show f ∈ W from W.sub_mem (mem _) (W.smul_mem _ (mem _))) (show g ∈ W from mem _)
    fa ((gz _).mpr (.inl (.inl rfl))) fx ((gz _).mpr (.inr (.inl rfl))) nf ng z
  rw [fe,sub_eq_zero,gz,or_iff_right az] at key
  simp only [project,ite_eq_right ez,ite_eq_right dx,Option.some.injEq,div_eq_iff ez]
  exact key

end Theta
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.project_fibers
