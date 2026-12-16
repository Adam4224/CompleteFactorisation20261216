module

public import BitYRetainProduct

@[expose] public section

/-! Thinning only evaluates the continuation when the guard succeeds.
A failed guard uses a fixed return closure and reads no bits. -/
noncomputable section
namespace BitYRetainProduct
open BitXCode BitYCost BitYPre
open BitXCode (index nums)
open BitYCarried (push previous enter Valid prime_size prime_prod)
open BitYDelayed (delay)
open BitYDelayCost (head closure)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3400000
variable {W i j k p n : ℕ} {x y z ρ η : T} {ps : List ℕ}


noncomputable def guard : T :=
  .app (.app leCode (.app (.app addCode (index 0)) (.literal (num 1))))
    (.app fold (.app (.lam (.fst (index 0))) (index 3)))

noncomputable def failure : T := .lam (.app (.app pairCode (.literal .nil)) (index 0))

def productFee (W : ℕ) := cost W+53*W+400

theorem productFee_rate {X : ℕ→Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x=>productFee (w N x)) :=
  ((rate h).add ((Rate.c 53).left h)).add (Rate.c 400)

variable {a K : ℕ} {d go : T}

theorem check (r : Within (index 0) ρ (num a) 2) (w : a.size≤W)
    (v : Valid ps) (h : ps.prod.size≤W)
    (x : Within (index 3) ρ (.pair (nums ps) (.pair .nil .nil)) 8) :
    Within guard ρ (.bit (decide (a+1≤ps.prod))) (cost W+53*W+300) := by
  have arg : Within (.app (.lam (.fst (index 0))) (index 3)) ρ (nums ps) 13 :=
    Within.app .lam x Within.arg.left
  have y := folded v h arg
  have c := le_apply (add_apply r (Within.literal (y:=num 1))) y
  have m := min_le_right (a+1).size ps.prod.size
  have n : Nat.size 1=1 := rfl
  exact c.mono (by omega)

def Runnable (f ρ : T) (K : ℕ) :=
  ∃ g, Within f ρ g K ∧ ∀ b : List Bool, ∃ y, Call g (.bits b) y K

theorem decline (ρ : T) : Runnable failure ρ 25 := by
  let body := T.app (.app pairCode (.literal .nil)) (index 0)
  refine ⟨.pair body ρ,Within.lam.mono (by decide),?_⟩
  intro b
  refine ⟨.pair .nil (.bits b),Call.body ?_⟩
  exact (Within.app (.app .lam .literal .lam) Within.arg
    (Within.outer.left.mk Within.arg)).mono (by decide)

theorem thinning (r : Within (index 0) ρ (num a) 2) (w : a.size≤W)
    (v : Valid ps) (h : ps.prod.size≤W)
    (x : Within (index 3) ρ (.pair (nums ps) (.pair .nil .nil)) 8)
    (yes : a+1≤ps.prod → Runnable go ρ K) :
    Runnable (.branch guard failure go) ρ (K+productFee W) := by
  have c := check r w v h x
  by_cases small : a+1≤ps.prod
  · rw [decide_eq_true small] at c
    obtain ⟨f,u,t⟩ := yes small
    refine ⟨f,(c.yes u).mono (by unfold productFee; omega),fun b=>?_⟩
    obtain ⟨y,z⟩ := t b
    exact ⟨y,z.mono (Nat.le_add_right _ _)⟩
  · rw [decide_eq_false small] at c
    obtain ⟨f,u,t⟩ := decline ρ
    refine ⟨f,(c.no u).mono (by unfold productFee; omega),fun b=>?_⟩
    obtain ⟨y,z⟩ := t b
    exact ⟨y,z.mono (by unfold productFee; omega)⟩

end BitYRetainProduct
#print axioms BitYRetainProduct.thinning
