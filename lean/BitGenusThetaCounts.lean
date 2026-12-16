module

public import BitGenusTraceGroups
public import BitGenusThetaFamily

@[expose] public section

/-! Recover the two point counts without a map to the projective line. -/
noncomputable section
namespace BitGenusTraceDynamics
open LPPActualPicard LPPWeilBox BitGenusPeriodic BitGenusTheta BitGenusGeometricMark
open BitGenusDoubleCover BitGenusAbelCount
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

variable {G : Type} [AddCommGroup G] (D : Theta G) {f : G ≃+ G} (h : D.Stable f)
variable {q r s : ℝ} {n : ℕ}

theorem fin_order {α : Type} (e : (Nat.card α : ℝ) = order q r s) (b : Bounds q r s) :
    Finite α := by
  refine (Nat.card_ne_zero.mp ?_).2
  intro z
  rw [z,Nat.cast_zero] at e
  nlinarith [b.large,b.size.1]

def X (n : ℕ) := (Nat.card (Fix ((D.perm h)^[n])) : ℝ)
def T (n : ℕ) := (Nat.card (Fix (D.flip ∘ (D.perm h)^[n])) : ℝ)

theorem tower_abel (fin : ∀ m : ℕ, 0 < m → Finite {y : G // f^[m] y = y}) (hn : 0 < n)
    (plus : (Nat.card (Fix (f^[n])) : ℝ) = order q r s)
    (neg : (Nat.card (Fix (minus (f^[n]))) : ℝ) = order q (-r) (-s))
    (b : Bounds q r s) : Abel q r s (X D h n) (T D h n) (X D h (n+n)) := by
  let u : D.S → D.S := (D.perm h)^[n]
  let v := D.flip ∘ u
  let w := f^[n]
  have comm : ∀ x, u (D.flip x) = D.flip (u x) :=
    (show Function.Commute (D.perm h) D.flip from D.comm h).iterate_left n
  have square : v ∘ v = u ∘ u := by
    funext x
    exact (congrArg D.flip (comm (u x))).trans (D.flip_flip _)
  have comm' : ∀ x, v (D.flip x) = D.flip (v x) := fun x => congrArg D.flip (comm x)
  have acts (z) : D.abel.d (pairF u z) = w (D.abel.d z) := by
    change (u z.1).val + (u z.2).val - D.c = f^[n] (z.1.val + z.2.val - D.c)
    unfold u
    rw [D.perm_iterate,D.perm_iterate,sub_eq_add_neg,sub_eq_add_neg,
      iter_add,iter_add,iter_neg,Function.iterate_fixed (D.center_fixed h) n]
  have twists (z) : D.abel.d (pairF v z) = minus w (D.abel.d z) := by
    rw [minus,← acts]
    change D.c - (u z.1).val + (D.c - (u z.2).val) - D.c =
      -((u z.1).val + (u z.2).val - D.c)
    abel
  have zero : w D.abel.origin = D.abel.origin := Function.iterate_fixed (map_zero f) n
  have mz : minus w D.abel.origin = D.abel.origin := (congrArg Neg.neg zero).trans neg_zero
  let e : Anti u D.flip ≃ Fix v :=
    { toFun := fun x => ⟨x.val,(congrArg D.flip x.2).trans (D.flip_flip x.val)⟩
      invFun := fun x => ⟨x.val,D.flip_flip.injective (x.2.trans (D.flip_flip x.val).symm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' : Anti v D.flip ≃ Fix u :=
    { toFun := fun x => ⟨x.val,D.flip_flip.injective x.2⟩
      invFun := fun x => ⟨x.val,congrArg D.flip x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Finite (Fix u) := (D.curve h fin).finite n hn
  let : Finite (Fix (u ∘ u)) := by
    unfold u
    rw [← Function.iterate_add]
    exact (D.curve h fin).finite _ (by omega)
  let : Finite (Fix (v ∘ v)) := by rw [square]; infer_instance
  let : Finite (Fix v) := Finite.of_injective
    (fun x => (⟨x.val,(congrArg v x.2).trans x.2⟩ : Fix (v ∘ v)))
    (fun _ _ a => Subtype.ext (congrArg (fun z : Fix (v ∘ v) => z.val) a))
  let : Finite (Anti u D.flip) := Finite.of_equiv _ e.symm
  let : Finite (Anti v D.flip) := Finite.of_equiv _ e'.symm
  let : Finite (Fix w) := fin_order plus b
  let : Finite (Fix (minus w)) := fin_order neg b.negative
  have one := count D.abel D.flip_flip comm acts zero
  have other := count D.abel D.flip_flip comm' twists mz
  rw [Nat.card_congr e] at one
  rw [Nat.card_congr e',square] at other
  unfold X T
  rw [Function.iterate_add]
  refine ⟨by positivity,by positivity,by positivity,?_,?_⟩
  · rw [← plus]
    exact_mod_cast one
  · rw [← neg]
    exact_mod_cast other

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {I : Pairs p a b}

theorem actual (R : Regular p a b) (ord : ¬(p:ℤ)∣b) (B : Rational I)
    (stage : Stage R I n q r s) :
    (Nat.card (Points (B.curve R ord) n) : ℝ) = expected q r s := by
  apply unique (Stage R I) (X B.divisor B.stable) (T B.divisor B.stable)
    (step R I) (fun h => h.2.1) _ stage
  intro m Q U V st
  exact tower_abel _ _ (finite_fixed I R ord) st.1 (group_order R I ord st)
    (anti_order R I st ord) st.2.1

theorem counts_without_projection (R : Regular p a b) (ord : ¬(p:ℤ)∣b) (B : Rational I) :
    (Nat.card (Points (B.curve R ord) 1) : ℤ) = (p:ℤ)+1-a ∧
    (Nat.card (Points (B.curve R ord) 2) : ℤ) = (p:ℤ)^2+1-(a^2-2*(b+2*(p:ℤ))) := by
  obtain ⟨r,s,bounds,sum,prod⟩ := roots R.large R.box
  have st := start R I bounds sum prod
  have one := actual R ord B st
  have two := actual R ord B (step R I st)
  have first : expected p r s = (p:ℝ)+1-a := by rw [← sum]; unfold expected; ring
  have second : expected ((p:ℝ)^2) (next p r) (next p s) =
      (p:ℝ)^2+1-((a:ℝ)^2-2*((b:ℝ)+2*p)) := by
    rw [← sum,← prod]
    unfold expected next
    ring
  rw [first] at one
  rw [second] at two
  constructor
  · exact_mod_cast one
  · exact_mod_cast two

end BitGenusTraceDynamics
set_option linter.hashCommand false in
#print axioms BitGenusTraceDynamics.counts_without_projection
