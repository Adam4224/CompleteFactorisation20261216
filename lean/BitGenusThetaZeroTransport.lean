module

public import BitGenusThetaResidualRank

@[expose] public section

/-! A bijection respecting the involution and transporting the zero
sets of the restricted level-four sections induces an additive equivalence. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)
variable {K : Type} [Field K]

structure System (W : Submodule K (T.S → K)) : Prop where
  finite : {z | T.flip z = z}.Finite
  cut : ∀ {a b : G}, a ≠ 0 → b ≠ 0 → -(a+b) ≠ 0 → ∀ {z : T.S}, T.Miss (-(a+b)) z →
    ∃ f ∈ W, ∀ u, f u = 0 ↔ T.Base a b z u ∨ T.Hit (-(a+b)) u
  unique : ∀ {a b : G}, T.Free a → T.Free b → T.Apart a b → T.Apart a (-b) →
    ∀ {z : T.S}, T.Miss a z → T.Miss b z → T.flip z ≠ z →
    ∀ {f u}, f ∈ W → f ≠ 0 → u ∈ W →
      (∀ t, T.Base a b z t → f t = 0) → (∀ t, T.Base a b z t → u t = 0) →
      ∃ c : K, ∀ t, u t = c * f t

theorem cut_nonzero {a b c : G} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    {z : T.S} {f : T.S → K} (h : ∀ u, f u = 0 ↔ T.Base a b z u ∨ T.Hit c u) :
    f ≠ 0 := by
  have fin := (((T.hits_finite na).union (T.hits_finite nb)).union
    (show ({z,T.flip z} : Set T.S).Finite by simp)).union (T.hits_finite nc)
  intro eq
  let : Infinite T.S := T.infinite.to_subtype
  obtain ⟨u,_,nu⟩ := Set.infinite_univ.exists_notMem_finite fin
  rcases (h u).mp (congrFun eq _) with (ha|hb|hz)|hc
  · exact nu (.inl (.inl (.inl ha)))
  · exact nu (.inl (.inl (.inr hb)))
  · exact nu (.inl (.inr hz))
  exact nu (.inr hc)

variable {H : Type} [AddCommGroup H] (V : Theta H) (e : T.S ≃ V.S)
variable {W : Submodule K (T.S → K)} {W' : Submodule K (V.S → K)}

def Transfers (W : Submodule K (T.S → K)) (W' : Submodule K (V.S → K)) :=
  ∀ f ∈ W, ∃ g ∈ W', ∀ x, g (e x) = 0 ↔ f x = 0

theorem respects_of_transfer (flip : ∀ x, e (T.flip x) = V.flip (e x))
    (S : T.System W) (S' : V.System W') (tr : T.Transfers V e W W') :
    T.Respects V e := by
  intro a b clean
  by_cases dis : T.Apart a (-b)
  case neg => exact T.carry_opposite V e flip dis
  obtain ⟨ha,hb,hc,ab,ac,bc⟩ := clean
  let F := T.carry V e
  let c := -(a+b)
  let d := -(F a + F b)
  have nd : d ≠ 0 := by
    intro h
    have eq : F a = -F b := eq_neg_of_add_eq_zero_left (neg_eq_zero.mp h)
    have k : a = -b := (T.carry_bijective V e flip).injective (eq.trans (T.carry_neg V e flip b).symm)
    obtain ⟨⟨x,y⟩,he⟩ := T.onto a
    exact dis x ⟨y,he⟩ ⟨y,he.trans k⟩
  have fa := T.carry_free V e flip ha
  have fb := T.carry_free V e flip hb
  have fc : V.Free (F c) := T.carry_free V e flip hc
  have bad := (((S'.finite.union (V.miss_finite fa.1)).union
    (V.miss_finite fb.1)).union (V.miss_finite fc.1)).union (V.miss_finite nd)
  let : Infinite V.S := V.infinite.to_subtype
  obtain ⟨w,_,nw⟩ := Set.infinite_univ.exists_notMem_finite bad
  obtain ⟨z,rfl⟩ := e.surjective w
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at nw
  obtain ⟨⟨⟨⟨nz,ma⟩,mb⟩,mc⟩,md⟩ := nw
  have mz : T.Miss c z := by
    have m := mc
    unfold Miss at m
    rw [← flip,T.carry_hit V e flip,T.carry_hit V e flip] at m
    exact m
  obtain ⟨f,fm,hf⟩ := S.cut ha.1 hb.1 hc.1 mz
  obtain ⟨g,gm,hg⟩ := tr _ fm
  have gn : g ≠ 0 := fun h => T.cut_nonzero ha.1 hb.1 hc.1 hf
    (funext fun x => (hg _).mp (congrFun h (e x)))
  obtain ⟨u,um,hu⟩ := S'.cut fa.1 fb.1 nd md
  have gz (t) (h : V.Base (F a) (F b) (e z) t) : g t = 0 := by
    obtain ⟨x,rfl⟩ := e.surjective t
    rw [hg,hf]
    unfold Base orbit at h
    rw [← flip,e.injective.eq_iff,e.injective.eq_iff,T.carry_hit V e flip,T.carry_hit V e flip] at h
    exact .inl h
  have di : V.Apart (F a) (-F b) := by
    rw [show -F b = F (-b) from (T.carry_neg V e flip b).symm]
    exact T.carry_apart V e flip dis
  obtain ⟨k,hk⟩ := S'.unique fa fb (T.carry_apart V e flip ab) di ma mb nz gm gn um gz
    (fun t h => (hu t).mpr (.inl h))
  have eq : F c = d := by
    apply V.hit_subset fc nd
    intro t ht
    obtain ⟨x,rfl⟩ := e.surjective t
    have hx := (T.carry_hit V e flip _ _).mp ht
    have zero := (hg x).mpr ((hf _).mpr (.inr hx))
    have v := (hu _).mp (show u (e x) = 0 by rw [hk,zero,mul_zero])
    rcases v with (h|h|h)|h
    · exact (ac x ((T.carry_hit V e flip _ _).mp h) hx).elim
    · exact (bc x ((T.carry_hit V e flip _ _).mp h) hx).elim
    · exact (h.elim (fun l => mc.1 (l ▸ ht)) (fun l => mc.2 (l ▸ ht))).elim
    exact h
  exact neg_injective ((T.carry_neg V e flip (a+b)).symm.trans eq)

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.respects_of_transfer
