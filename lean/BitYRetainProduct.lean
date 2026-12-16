module

public import BitYCarriedInsert
public import BitYRetainRange

@[expose] public section

/-! Price the delayed list product emitted in the rectangle thinning
test. Use positivity to charge every suffix at the total product width. -/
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


noncomputable def step : T :=
  let choose := T.lam (.lam (.lam (.app (.app (.app BitYChoices.listCases (index 2))
    (.app (index 1) YPrograms.code.Unit.unit)) (.lam (.lam
      (.app (.app (index 2) (index 1)) (index 0)))))))
  let go := T.lam (.lam (.lam (.app (.app (index 6) (index 2))
    (.app (.lam (.app .arg (.literal .nil))) (index 0)))))
  .app (.app (.app (.app choose (index 1)) (.lam (.lam (index 4)))) go) (index 0)

noncomputable def foldBody :=
  (((BitYDelayed.call BitYDelayed.tail).lam.lam.app (index 0)).app
    ((step.lam.lam.lam.lam.app (index 2)).app (index 1)))

noncomputable def op := ((mulCode.app (index 1)).app (index 0))
noncomputable def fold := ((foldBody.lam.lam.lam.app op.lam.lam).app (num 1).literal)

noncomputable def fn (ρ : T) := T.pair op.lam ρ
noncomputable def layer (ρ η : T) :=
  push (num 1) step.lam.lam (push (fn ρ) step.lam.lam.lam η)
noncomputable def worker (ρ η : T) := T.pair step.lam (layer ρ η)

def fee (W n : ℕ) := n*(W*(64*W+60)+500)+250

theorem loop (v : Valid ps) (h : ps.prod.size≤W) (ρ η z : T) :
    Call (delay BitYDelayed.tail (nums ps) (worker ρ η) z) .nil (num ps.prod)
      (fee W ps.length) := by
  induction ps with
  | nil =>
    let e := push .nil step (push .nil step.lam (layer ρ η))
    have u := within_eval% step at e using []
    have t := head (BitYDelayCost.stop BitYDelayed.tail (worker ρ η) z)
      (Call.body Within.lam) (Call.body u)
    exact t.mono (by simp [fee])
  | cons p ps ih =>
    have ok : Valid ps := fun a ha=>v a (List.mem_cons_of_mem _ ha)
    have a : 0<p := (v _ List.mem_cons_self).pos
    have b : 0<ps.prod := lt_of_lt_of_le (by positivity : 0<2^ps.length) (prime_prod ok)
    rw [List.prod_cons] at h ⊢
    have pw := (Nat.size_le_size (Nat.le_mul_of_pos_right p b)).trans h
    have tw := (Nat.size_le_size (Nat.le_mul_of_pos_left ps.prod a)).trans h
    let e := push (delay BitYDelayed.tail (nums ps) (worker ρ η) z) step
      (push (nums (p::ps)) step.lam (layer ρ η))
    have u := within_eval% step at e using [previous (ih ok tw),mul_apply]
    have t := head (BitYDelayCost.list (num p) (nums ps) (worker ρ η) z)
      (Call.body Within.lam) (Call.body u)
    have c := Nat.mul_le_mul pw (Nat.add_le_add_right (Nat.mul_le_mul_left 64 tw) 60)
    exact t.mono (by unfold fee; rw [List.length_cons,Nat.succ_mul ps.length]; omega)

def cost (W : ℕ) := fee W W+100

theorem folded (v : Valid ps) (h : ps.prod.size≤W) (a : Within x ρ (nums ps) i) :
    Within (.app fold x) ρ (num ps.prod) (i+cost W) := by
  let e := push (nums ps) foldBody
    (push (num 1) foldBody.lam (push (fn ρ) foldBody.lam.lam ρ))
  have init : Within ((step.lam.lam.lam.lam.app (index 2)).app (index 1)) e (worker ρ e) 15 :=
    Within.app (.app .lam (indexed 2 rfl) .lam) (indexed 1 rfl) .lam
  have c := enter (loop v h ρ e (closure BitYDelayed.tail (nums ps) e)) (indexed 0 rfl) init
  have b := Nat.mul_le_mul_right (W*(64*W+60)+500) (prime_size v h)
  exact (Within.app (.app (.app .lam .lam .lam) .literal .lam) a c).mono (by unfold cost fee; omega)

theorem rate {X : ℕ→Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x=>cost (w N x)) := by
  let c := Rate.c (X:=X)
  have step := (h.left (((c 64).left h).add (c 60))).add (c 500)
  exact ((h.left step).add (c 250)).add (c 100)

end BitYRetainProduct
#print axioms BitYRetainProduct.folded
