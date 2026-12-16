module

public import BitGenusThetaResidual
public import BitGenusThetaExtraTests

@[expose] public section

/-! Five independent evaluations in the even part and one sheet
difference leave at most one section through a base divisor. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)
open Module
variable {k K : Type} [Field K] {q : T.S → Option k}

theorem sample_base (fib : ∀ u v, q v = q u ↔ T.orbit u v)
    {a b : G} (ha : T.Free a) (hb : T.Free b) (ab : T.Apart a b) (ab' : T.Apart a (-b))
    {z : T.S} (ma : T.Miss a z) (mb : T.Miss b z) :
    ∃ w : Fin 5 → T.S, w 0 = z ∧ Function.Injective (q ∘ w) ∧ ∀ i, T.Base a b z (w i) := by
  have cross (u v : T.S) (hu : T.Hit a u) (hv : T.Hit b v) : q u ≠ q v := by
    intro h
    rcases (fib v u).mp h with rfl|rfl
    · exact ab _ hu hv
    exact ab' _ hu (T.hit_neg hv)
  have diff {g : G} (m : T.Miss g z) {u : T.S} (h : T.Hit g u) : q u ≠ q z := by
    intro e
    rcases (fib z u).mp e with rfl|rfl
    · exact m.1 h
    exact m.2 h
  obtain ⟨⟨s,t⟩,rfl⟩ := T.onto a
  obtain ⟨⟨u,v⟩,rfl⟩ := T.onto b
  have s₁ := T.hit_left s t
  have s₂ := T.hit_right s t
  have u₁ := T.hit_left u v
  have u₂ := T.hit_right u v
  have e₁ : q t ≠ q s := mt (fib s t).mp (T.free_orbit ha)
  have e₂ : q v ≠ q u := mt (fib u v).mp (T.free_orbit hb)
  have e₃ := cross _ _ s₁ u₁
  have e₄ := cross _ _ s₁ u₂
  have e₅ := cross _ _ s₂ u₁
  have e₆ := cross _ _ s₂ u₂
  have d₁ := diff ma s₁
  have d₂ := diff ma s₂
  have d₃ := diff mb u₁
  have d₄ := diff mb u₂
  refine ⟨![z,s,t,u,v],rfl,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  intro i
  fin_cases i
  · exact .inr (.inr (.inl rfl))
  · exact .inl s₁
  · exact .inl s₂
  · exact .inr (.inl u₁)
  · exact .inr (.inl u₂)

theorem rigid_base (N : Net q K) (fib : ∀ u v, q v = q u ↔ T.orbit u v)
    {W : Submodule K (T.S → K)} (dim : Module.Finite K W ∧ finrank K W ≤ 7)
    (sub : N.E ≤ W) {a b : G} (ha : T.Free a) (hb : T.Free b)
    (ab : T.Apart a b) (ab' : T.Apart a (-b))
    {z : T.S} (ma : T.Miss a z) (mb : T.Miss b z)
    (ev : ∀ f ∈ N.E, f z = 0 → f (T.flip z) = 0)
    (sep : ∃ g ∈ W, g z = 0 ∧ g (T.flip z) ≠ 0)
    {f u : T.S → K} (fm : f ∈ W) (ne : f ≠ 0) (um : u ∈ W)
    (fz : ∀ t, T.Base a b z t → f t = 0) (uz : ∀ t, T.Base a b z t → u t = 0) :
    ∃ c : K, ∀ t, u t = c * f t := by
  obtain ⟨w,e,i,h⟩ := T.sample_base fib ha hb ab ab' ma mb
  obtain ⟨g,gm,gz,gn⟩ := sep
  obtain ⟨l,hl⟩ := N.five_tests w i (fun j => g (w j))
  have eq (j) : l.val (w j) = g (w j) := congrFun hl j
  have s := ev _ l.property (by rw [← e,eq,e,gz])
  obtain ⟨v,hv⟩ := Function.ne_iff.mp ne
  have l' : T.Base a b z (T.flip z) := .inr (.inr (.inr rfl))
  exact N.unique_seventh dim sub w i (a := T.flip z) (b := v) fm
    (W.sub_mem gm (sub l.property)) (fun j => fz _ (h j)) (fun j => sub_eq_zero.mpr (eq j).symm)
    (fz _ l') (by rw [Pi.sub_apply,s,sub_zero];exact gn) hv um (fun j => uz _ (h j)) (uz _ l')

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.rigid_base
