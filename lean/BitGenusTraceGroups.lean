module

public import BitGenusTracePowers
public import BitGenusPeriodicLang

@[expose] public section

/-! Lang's map splits the fixed-point count over the quadratic extension
into the product of the rational and anti-rational group orders. -/
noncomputable section
namespace BitGenusTraceDynamics
open LPPActualPicard LPPWeilBox BitGenusPeriodic BitGenusDoubleCover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8800

variable {G : Type} [AddCommGroup G]

def minus (u : G → G) (x : G) := - u x

theorem iter_add (f : G ≃+ G) (n : ℕ) (x y : G) :
    f^[n] (x+y) = f^[n] x + f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

theorem iter_neg (f : G ≃+ G) (n : ℕ) (x : G) :
    f^[n] (-x) = - f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_neg]

theorem minus_sq (u : G → G) (neg : ∀ x, u (-x) = -u x) :
    minus u ∘ minus u = u ∘ u := by
  funext x
  simp only [Function.comp_apply,minus,neg,neg_neg]

theorem split (u : G → G) (add : ∀ x y, u (x+y) = u x + u y)
    (neg : ∀ x, u (-x) = -u x) (onto : ∀ x, ∃ y, u y - y = x) :
    Nonempty (Fix (u ∘ u) ≃ Fix u × Fix (minus u)) := by
  have sub (x y) : u (x-y) = u x - u y := by rw [sub_eq_add_neg,add,neg,sub_eq_add_neg]
  have m (z : Fix (minus u)) : u z.val = -z.val := by
    exact (neg_neg _).symm.trans (congrArg Neg.neg z.property)
  choose v hv using (fun z : Fix (minus u) => onto z.val)
  have pair (x : G) (hx : u (u x) = x) : minus u (u x-x) = u x-x := by
    rw [minus,sub,hx,neg_sub]
  let d (z : Fix (u ∘ u)) : Fix (minus u) := ⟨_,pair z.val z.property⟩
  let proj (z : Fix u × Fix (minus u)) := z.1.val + v z.2
  have diff (z : Fix u × Fix (minus u)) : u (proj z) - proj z = z.2.val := by
    unfold proj
    rw [add,z.1.property,add_sub_add_left_eq_sub,hv]
  have fixed (z : Fix u × Fix (minus u)) : u (u (proj z)) = proj z := by
    have e := congrArg u (diff z)
    rw [sub,m,← diff z,neg_sub] at e
    exact sub_left_inj.mp e
  let g : Fix u × Fix (minus u) → Fix (u ∘ u) := fun z => ⟨proj z,fixed z⟩
  have dg (z) : d (g z) = z.2 := Subtype.ext (diff z)
  refine ⟨(Equiv.ofBijective g ⟨?_,?_⟩).symm⟩
  · intro x y h
    have he : x.2 = y.2 := by rw [← dg x,← dg y,h]
    have eq : x.1.val + v x.2 = y.1.val + v y.2 := congrArg Subtype.val h
    rw [he] at eq
    exact Prod.ext (Subtype.ext (add_right_cancel eq)) he
  · intro z
    have e : u (v (d z)) - v (d z) = u z.val - z.val := hv (d z)
    have h : u (z.val - v (d z)) = z.val - v (d z) := by
      rw [sub,sub_eq_iff_eq_add.mp e]
      abel
    exact ⟨(⟨_,h⟩,d z),Subtype.ext (sub_add_cancel _ _)⟩

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {q r s : ℝ} {n : ℕ}
variable (R : Regular p a b) (I : Pairs p a b) (ord : ¬(p:ℤ)∣b)

theorem anti_order (h : Stage R I n q r s) (ordinary : ¬(p:ℤ)∣b) :
    (Nat.card (Fix (minus ((F I)^[n]))) : ℝ) = order q (-r) (-s) := by
  obtain ⟨e⟩ := split _ (iter_add (F I) n) (iter_neg (F I) n) (lang I R ordinary h.1)
  have h2 := group_order R I ordinary (step R I h)
  rw [Function.iterate_add] at h2
  change (Nat.card (Fix ((F I)^[n] ∘ (F I)^[n])) : ℝ) = _ at h2
  rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul] at h2
  have g : (Nat.card (Fix ((F I)^[n])) : ℝ) = order q r s := group_order R I ordinary h
  rw [g] at h2
  have pos : 0 < order q r s := by nlinarith [h.2.1.large,h.2.1.size.1]
  apply mul_left_cancel₀ pos.ne'
  rw [h2]
  unfold order next
  ring

end BitGenusTraceDynamics
set_option linter.hashCommand false in
#print axioms BitGenusTraceDynamics.anti_order
