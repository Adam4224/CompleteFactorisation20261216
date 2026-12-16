module

public import BitYPreSetupData
public import BitYPreNormalize

@[expose] public section

/-! Guarded setup performs the four reached gcd tests before returning
the scaled genus-two curve and starting point. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseSetup (Prepared guard guards prepared scaled setup rawU rawV rawF)

variable {S : Type} {e : S → T} {w n : S → ℕ}

theorem unit_guard_fast {a : ∀ s, ZMod (n s)} (ctx : Modulus e w n) (c : Coeff e w n a) :
    Fast e w (fun s => resultTree (fun _ => .nil) (guard (a s))) := by
  let r := fun s => guardResult (a s)
  let next := fun (_ : S) (x : Bool) => if x then Result.ok () else Result.invalid
  have pre : Fast e w (fun s => resultTree T.bit (r s)) := guard_fast ctx c
  have last : Fast (fun u : ResultInput r => .pair (e u.1.1) (.bit u.1.2)) (fun u => w u.1.1)
      (fun u => resultTree (fun _ => .nil) (next u.1.1 u.1.2)) := by
    have bit : Fast (fun u : ResultInput r => .pair (e u.1.1) (.bit u.1.2)) (fun u => w u.1.1)
        (fun u => .bit u.1.2) := Fast.input.right
    apply Fast.split bit
    · exact (Fast.const (.pair (.tag 0) (.pair .nil .nil))).output_eq (fun u => by
        have yes : u.1.1.2=true := u.2
        simp only [next,yes,ite_true,resultTree])
    · exact (Fast.const (.pair (.tag 2) .nil)).output_eq (fun u => by
        have no : u.1.1.2=false := u.2
        simp only [next,no,Bool.false_eq_true,ite_false,resultTree])
  exact (Fast.result_bind (k := next) (fun _ => T.bit) (fun _ _ => .nil) pre last).output_eq (fun s => by
    unfold r guardResult BitCantorDenseSetup.guard
    rw [BitScreenArithmetic.guard_value]
    cases GenusTwoCompositeDraw.test (a s) <;> rfl)

theorem guard_then {A : S → Type} {g : S → Result Unit} {k : ∀ s, Result (A s)} (out : ∀ s, A s → T)
    (check : Fast e w (fun s => resultTree (fun _ => .nil) (g s)))
    (later : Fast e w (fun s => resultTree (out s) (k s))) :
    Fast e w (fun s => resultTree (out s) ((g s).bind (fun _ => k s))) := by
  apply Fast.result_bind (fun _ _ => .nil) out check
  exact Fast.bind (fun u : ResultInput g => u.1.1) Fast.input.left later

def preparedTree {n : ℕ} (a : Prepared n) : T :=
  .pair (denseTree a.f) (.pair (denseTree a.u) (.pair (denseTree a.v) .nil))

theorem setup_fast : Fast TapeInput.tree TapeInput.width (fun s => resultTree preparedTree (setup s.x)) := by
  let m := TapeInput.modulus
  have scaled_one {p : (s : TapeInput) → Dense (ZMod s.n)} (v : Vector TapeInput.tree TapeInput.width TapeInput.n p)
      (k : ℕ) : Vector TapeInput.tree TapeInput.width TapeInput.n
        (fun s => scaled (GuardedCantorSetup.lead s.x) k (p s)) :=
    Vector.scale m (Coeff.pow m TapeInput.lead k) (Vector.varScale m (Coeff.inv m TapeInput.lead) v)
  have field := scaled_one TapeInput.f 4
  have ac := scaled_one TapeInput.u 2
  have bc := scaled_one TapeInput.v 2
  have finish : Fast TapeInput.tree TapeInput.width (fun s => resultTree preparedTree (.ok (prepared s.x))) :=
    Fast.ok_tree (fun _ => preparedTree) (field.fast.pair (ac.fast.pair (bc.fast.pair (Fast.const .nil))))
  obtain ⟨g₁,g₂,g₃⟩ := TapeInput.scalars
  have guards₀ := guard_then (fun (_ : TapeInput) (_ : Unit) => .nil) (unit_guard_fast m g₃)
    (Fast.const (resultTree (fun _ : Unit => .nil) (.ok ())))
  have guards₁ := guard_then (fun (_ : TapeInput) (_ : Unit) => .nil) (unit_guard_fast m g₂) guards₀
  have guards₂ := guard_then (fun (_ : TapeInput) (_ : Unit) => .nil) (unit_guard_fast m g₁) guards₁
  have rest := guard_then (fun _ => preparedTree) guards₂ finish
  exact guard_then (fun _ => preparedTree) (unit_guard_fast m TapeInput.lead) rest

end BitYPre
