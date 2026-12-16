module

public import BitGenusThetaMoving

@[expose] public section

/-! It suffices to verify the addition law on disjoint six-point
relations. A common generic translate removes all exceptional sums. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)

def Clean (a b : G) : Prop :=
  T.Free a ∧ T.Free b ∧ T.Free (-(a+b)) ∧ T.Apart a b ∧ T.Apart a (-(a+b)) ∧ T.Apart b (-(a+b))

theorem typical_clean [Finite (Two G)] {a : G} (ha : T.Free a) :
    T.Typical (T.Clean a) := by
  have sep := T.typical_apart ha.1
  apply (T.typical_free.both ((T.typical_free.negate.shift a).both
    (sep.both ((sep.negate.shift a).both ((T.typical_ne a).both (T.moving_small ha.1)))))).mono
  rintro b ⟨hb,hc,ab,ac,ne,h⟩
  exact ⟨ha,hb,hc,ab,ac,h ne hb.1 hc.1⟩

variable {H : Type} [AddCommGroup H] (V : Theta H) (e : T.S ≃ V.S)

def carry (a : G) := V.sum (e (T.onto a).choose.1,e (T.onto a).choose.2)

variable (flip : ∀ x, e (T.flip x) = V.flip (e x))
include flip in
theorem carry_sum (x y : T.S) : T.carry V e (T.sum (x,y)) = V.sum (e x,e y) := by
  let z := (T.onto (T.sum (x,y))).choose
  have eq : T.sum z = T.sum (x,y) := (T.onto _).choose_spec
  change V.sum (e z.1,e z.2) = _
  by_cases n : T.sum (x,y) = 0
  · have h := (T.canonical z).mp (eq.trans n)
    have j : y = T.flip x := (T.canonical _).mp n
    rw [h,j,flip,flip]
    exact ((V.canonical _).mpr rfl).trans ((V.canonical _).mpr rfl).symm
  rcases T.unique _ _ n eq with h|h
  · rw [h]
  · rw [h];exact V.abel.symm (e x,e y)

include flip in
theorem carry_bijective : Function.Bijective (T.carry V e) := by
  have rev (x) : e.symm (V.flip x) = T.flip (e.symm x) := by
    rw [← e.apply_symm_apply x,← flip,e.symm_apply_apply,e.symm_apply_apply]
  have left : Function.LeftInverse (V.carry T e.symm) (T.carry V e) := by
    intro g
    obtain ⟨⟨x,y⟩,rfl⟩ := T.onto g
    rw [T.carry_sum V e flip,V.carry_sum T e.symm rev,e.symm_apply_apply,e.symm_apply_apply]
  refine ⟨left.injective,fun h => ?_⟩
  obtain ⟨⟨x,y⟩,rfl⟩ := V.onto h
  exact ⟨T.sum (e.symm x,e.symm y),by rw [T.carry_sum V e flip,e.apply_symm_apply,e.apply_symm_apply]⟩

def Respects := ∀ a b : G, T.Clean a b → T.carry V e (a+b) = T.carry V e a + T.carry V e b

variable [Finite (Two G)] (law : T.Respects V e)
include law flip in
theorem increments (a : G) :
    T.Typical (fun z => T.carry V e (a+z) = T.carry V e a + T.carry V e z) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := T.onto a
  obtain ⟨w,hx,hy⟩ := T.outside x y
  let s := T.sum (x,w)
  let t := T.sum (T.flip w,y)
  have ns : T.Free s := T.free_pair (fun h => hx (.inl h)) (fun h => hx (.inr h))
  have nt : T.Free t := T.free_pair
    (fun h => hy (T.orbit_symm (.inr h))) (by rw [T.flip_flip]; exact fun h => hy (.inl h.symm))
  have eq : T.sum (x,y) = s+t := by simp only [s,t,sum,Theta.flip];abel
  have add : T.carry V e (s+t) = T.carry V e s + T.carry V e t := by
    rw [← eq]
    unfold s t
    rw [T.carry_sum V e flip,T.carry_sum V e flip,T.carry_sum V e flip,flip]
    simp only [sum,Theta.flip]
    abel
  rw [eq]
  apply ((T.typical_clean nt).both ((T.typical_clean ns).shift t)).mono
  rintro z ⟨i,j⟩
  rw [add_assoc,law _ _ j,law _ _ i,add,add_assoc]

include law flip in
theorem carry_add (rich : T.Rich) (a b : G) :
    T.carry V e (a+b) = T.carry V e a + T.carry V e b := by
  have h := T.increments V e flip law
  obtain ⟨z,hz,hb,ha⟩ := ((h (a+b)).both ((h b).both ((h a).shift b))).some rich
  rw [add_assoc,ha,hb,← add_assoc] at hz
  exact add_right_cancel hz.symm

def groupMap (flip : ∀ x, e (T.flip x) = V.flip (e x)) (law : T.Respects V e) (rich : T.Rich) :
    G ≃+ H := { Equiv.ofBijective _ (T.carry_bijective V e flip) with
      map_add' := T.carry_add V e flip law rich }

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.groupMap
