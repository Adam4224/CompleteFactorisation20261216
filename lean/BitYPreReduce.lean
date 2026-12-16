module

public import BitYPreCompose
public import BitYPreDivision

@[expose] public section

/-! The final genus-two reduction and the fixed tree for one point addition. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseStep (Pair reduce addPoint compose)
open BitCantorDenseDegree (degree)

variable {S : Type} {e : S → T} {w n : S → ℕ}

theorem reduce_after_quotient {x v : ∀ s, Dense (ZMod (n s))}
    (divide : DenseDivisionFast) (ctx : Modulus e w n) (x₀ : Vector e w n x) (v₀ : Vector e w n v) :
    Fast e w (fun s => resultTree pointTree ((BitCantorDenseEuclid.normalize (x s)).bind fun z =>
      .ok ⟨z.1,BitCantorDenseDegree.trim (BitCantorDenseDivision.divMod (BitCantorDenseCoefficients.neg (v s)) z.1).2⟩)) := by
  let r := fun s => BitCantorDenseEuclid.normalize (x s)
  let src := fun u : ResultInput r => u.1.1
  let env := fun u : ResultInput r => T.pair (e (src u)) (normalizeTree u.1.2)
  have pre : Fast e w (fun s => resultTree normalizeTree (r s)) := normalize_fast ctx x₀
  apply Fast.result_bind (fun _ => normalizeTree) (fun _ => pointTree) pre
  have base : Fast env (w ∘ src) (e ∘ src) := Fast.input.left
  have m := ctx.rebase src base
  have v := v₀.rebase src base
  obtain ⟨A,ha⟩ := x₀.cap
  have d : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.1) :=
    ⟨⟨A,fun u => (normalize_width u.2).trans (ha _)⟩,Fast.input.right.left⟩
  have r := Vector.trim m (Vector.remainder divide m (Vector.neg m v) d)
  exact Fast.ok_tree (fun _ => pointTree) (d.fast.pair (r.fast.pair (Fast.const .nil)))

theorem reduce_fast {f : ∀ s, Dense (ZMod (n s))} {a : ∀ s, Pair (n s)}
    (divide : DenseDivisionFast) (ctx : Modulus e w n) (f₀ : Vector e w n f)
    (u₀ : Vector e w n (fun s => (a s).u)) (v₀ : Vector e w n (fun s => (a s).v)) :
    Fast e w (fun s => resultTree pointTree (reduce (f s) (a s))) := by
  have test := (Vector.degree ctx u₀).le_test (Num.const 2)
  apply Fast.split test
  · let r := fun t : {s // decide (degree (a s).u ≤ 2)=true} => t.1
    have u := u₀.pull r
    have v := v₀.pull r
    have out := Fast.ok_tree (fun _ => pointTree) (u.fast.pair (v.fast.pair (Fast.const .nil)))
    exact out.output_eq (fun s => by rw [reduce,ite_eq_left (of_decide_eq_true s.2)])
  · let r := fun t : {s // decide (degree (a s).u ≤ 2)=false} => t.1
    have m := ctx.pull r
    have g := f₀.pull r
    have u := u₀.pull r
    have v := v₀.pull r
    have one := Vector.cons (Coeff.one m) Vector.nil
    have square := Vector.mul m (Vector.mul m one v) v
    have p := Vector.sub m g square
    let src := fun t : QuotientInput (fun s => BitCantorDenseCoefficients.sub (f (r s))
        (BitCantorDenseCoefficients.pow (a (r s)).v 2)) (fun s => (a (r s)).u) => t.1.1
    let cap := fun t => T.pair (e (r (src t))) (denseTree t.1.2)
    have base : Fast cap (w ∘ r ∘ src) (e ∘ r ∘ src) := Fast.input.left
    have next := reduce_after_quotient divide (m.rebase src base) (exact_payload p u) (v.rebase src base)
    let k := fun s (x : Dense (ZMod (n (r s)))) =>
      (BitCantorDenseEuclid.normalize x).bind fun z =>
        Result.ok (⟨z.1,BitCantorDenseDegree.trim
          (BitCantorDenseDivision.divMod (BitCantorDenseCoefficients.neg (a (r s)).v) z.1).2⟩ : Pair (n (r s)))
    have out := exact_bind (k := k) (fun _ => pointTree) divide m p u next
    exact out.output_eq (fun s => by rw [reduce,ite_eq_right (of_decide_eq_false s.2)]; rfl)

theorem genus_add_fast :
    Fast AddInput.tree AddInput.width (fun s => resultTree pointTree (addPoint s.f s.a s.b)) := by
  let divide : DenseDivisionFast := dense_division_fast
  let r := fun s : AddInput => compose s.f s.a s.b
  have first : Fast AddInput.tree AddInput.width (fun s => resultTree pointTree (r s)) :=
    compose_fast divide AddInput.modulus AddInput.curve AddInput.au AddInput.av AddInput.bu AddInput.bv
  apply Fast.result_bind (fun _ => pointTree) (fun _ => pointTree) first
  let src := fun u : ResultInput r => u.1.1
  let env := fun u : ResultInput r => T.pair (src u).tree (pointTree u.1.2)
  have base : Fast env (AddInput.width ∘ src) (AddInput.tree ∘ src) := Fast.input.left
  have m := AddInput.modulus.rebase src base
  have f := AddInput.curve.rebase src base
  have caps (u : ResultInput r) := compose_width_bound (w := 7) (src u).fSize
    ((src u).auSize.trans (by decide)) ((src u).avSize.trans (by decide))
    ((src u).buSize.trans (by decide)) ((src u).bvSize.trans (by decide)) u.2
  have u : Vector env (AddInput.width ∘ src) (AddInput.n ∘ src) (fun u => u.1.2.u) :=
    ⟨⟨composedWidth 7,fun u => (caps u).1⟩,Fast.input.right.left⟩
  have v : Vector env (AddInput.width ∘ src) (AddInput.n ∘ src) (fun u => u.1.2.v) :=
    ⟨⟨divisionWidth (composedWidth 7),fun u => (caps u).2⟩,Fast.input.right.right.left⟩
  exact reduce_fast divide m f u v

end BitYPre
