module

public import BitGenusCMSampleBlocks
public import BitGenusThetaCopies

@[expose] public section

/-! A quadratic interpolation bound restricts to a linear one on a theta section. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
variable {X Y Z I J L K : Type} [Field K] {d e n m : ℕ}
variable {U : X → I → K} {V : X → J → K} {W : X → L → K}
open BitGenusTheta
variable {G : Type} [AddCommGroup G] {A : G → I → K}

def Growth (A : G → I → K) := ∃ c : ℕ, ∀ d : ℕ, 0 < d → Capacity A d (c*d^2)

theorem Law.restrict (a : Law A) (T : Theta G) (rich : T.Rich)
    (cuts : ∀ x ∉ T.S, ∃ f, Rep A e f ∧ f x ≠ 0 ∧ ∀ y ∈ T.S, f y = 0)
    (h : Growth A) :
    ∃ c : ℕ, ∀ d : ℕ, 0 < d → Capacity (fun x : T.S => A x.val) d (c*d) := by
  obtain ⟨c,h⟩ := h
  refine ⟨c*(2+2*e)^2,?_⟩
  intro d hd s hs
  obtain ⟨t,b,k⟩ := T.copies rich s d
  have l := h (2*d+t.card*(2*e)) (by omega)
  have q : t.card*s.card ≤ c*(2*d+t.card*(2*e))^2 := by
    refine Capacity.blocks (d := 2*d) (e := 2*e) t s (fun i x => x.val+i) l ?_ ?_
    · intro i _
      have u := (a.shift (-i)).pre (fun x : T.S => x.val+i)
      simp only [add_neg_cancel_right] at u
      exact hs.pull u
    intro i hi x hx j hj
    by_cases v : i = j
    · obtain ⟨m,n⟩ := Function.ne_iff.mp (a.ne (x.val+i))
      have y := (Rep.coord A m).pow (2*e)
      rw [one_mul] at y
      exact ⟨_,y,pow_ne_zero _ n,fun u => (u v).elim⟩
    obtain ⟨m,n,u⟩ := a.shift (-j) (x.val+i)
    obtain ⟨f,r,z,w⟩ := cuts _ (k _ hi _ hj v _ hx)
    refine ⟨_,Maps.pull u (r.pre (fun z => z + -j)),mul_ne_zero (pow_ne_zero _ n)
      (by rwa [← sub_eq_add_neg]),fun _ y _ => ?_⟩
    rw [add_neg_cancel_right,w _ y.property,mul_zero]
  rw [b] at q
  exact Nat.le_of_mul_le_mul_left (q.trans_eq (by ring)) hd

theorem Law.graph {B : G → J → K} (a : Law A) (b : Law B) (T : Theta G)
    (rich : T.Rich) (cuts : ∀ x ∉ T.S, ∃ f, Rep A e f ∧ f x ≠ 0 ∧ ∀ y ∈ T.S, f y = 0)
    (h : Growth A)
    (u : Maps (fun x : T.S => A x.val) (fun x : T.S => B x.val) m) :
    Growth (tensor A B) := by
  obtain ⟨c,j⟩ := a.restrict T rich cuts h
  refine ⟨(c*((1+m)*2))^2,fun d hd => ?_⟩
  have sur : Function.Surjective (fun p : T.S × T.S => p.1.val+p.2.val) := by
    intro z
    obtain ⟨x,w⟩ := T.onto (z-T.c)
    exact ⟨x,sub_left_inj.mp w⟩
  have v := (j ((1+m)*(2*d)) (by positivity)).tensor (d := 2*d) u
  exact ((a.product b).sum_bound (fun x : T.S => x.val) sur v).mono (by exact le_of_eq (by ring))
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Law.graph
