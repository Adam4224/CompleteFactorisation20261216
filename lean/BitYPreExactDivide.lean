module

public import BitYPreNormalize

@[expose] public section

/-! A guarded exact quotient uses one shared division and checks only the
leading coefficient of its remainder. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseDegree (lc)
open BitCantorDenseDivision (divMod)

def DenseDivisionFast : Prop :=
  ∀ {S : Type} {e : S → T} {w n : S → ℕ} {a b : ∀ s, Dense (ZMod (n s))},
    Modulus e w n → Vector e w n a → Vector e w n b →
    Fast e w (fun s => .pair (denseTree (divMod (a s) (b s)).1) (denseTree (divMod (a s) (b s)).2))

theorem Vector.quotient {S : Type} {e : S → T} {w n : S → ℕ} {a b : ∀ s, Dense (ZMod (n s))}
    (divide : DenseDivisionFast) (ctx : Modulus e w n) (ha : Vector e w n a) (hb : Vector e w n b) :
    Vector e w n (fun s => (divMod (a s) (b s)).1) := by
  obtain ⟨A,wa⟩ := ha.cap
  obtain ⟨B,wb⟩ := hb.cap
  exact ⟨⟨divisionWidth (max A B),fun s => (division_width ((wa s).trans (le_max_left _ _))
    ((wb s).trans (le_max_right _ _))).1⟩,(divide ctx ha hb).left⟩

theorem Vector.remainder {S : Type} {e : S → T} {w n : S → ℕ} {a b : ∀ s, Dense (ZMod (n s))}
    (divide : DenseDivisionFast) (ctx : Modulus e w n) (ha : Vector e w n a) (hb : Vector e w n b) :
    Vector e w n (fun s => (divMod (a s) (b s)).2) := by
  obtain ⟨A,wa⟩ := ha.cap
  obtain ⟨B,wb⟩ := hb.cap
  exact ⟨⟨divisionWidth (max A B),fun s => (division_width ((wa s).trans (le_max_left _ _))
    ((wb s).trans (le_max_right _ _))).2⟩,(divide ctx ha hb).right⟩

def exactOn {n : ℕ} (qr : Dense (ZMod n) × Dense (ZMod n)) : Result (Dense (ZMod n)) :=
  (guardResult (lc qr.2)).bind fun unit => if unit then .invalid else .ok qr.1

theorem exact_via_guard {n : ℕ} (a b : Dense (ZMod n)) :
    BitCantorDenseEuclid.exactDivide a b = exactOn (divMod a b) := by
  rw [BitCantorDenseEuclid.exactDivide,BitScreenArithmetic.guard_value]
  unfold exactOn guardResult
  cases GenusTwoCompositeDraw.test (lc (divMod a b).2) <;> rfl

theorem exact_divide_fast {S : Type} {e : S → T} {w n : S → ℕ} {a b : ∀ s, Dense (ZMod (n s))}
    (divide : DenseDivisionFast) (ctx : Modulus e w n) (ha : Vector e w n a) (hb : Vector e w n b) :
    Fast e w (fun s => resultTree denseTree (BitCantorDenseEuclid.exactDivide (a s) (b s))) := by
  let qr := fun s => divMod (a s) (b s)
  let env := fun s => T.pair (e s) (.pair (denseTree (qr s).1) (denseTree (qr s).2))
  have base : Fast env w e := Fast.input.left
  have nctx : Modulus env w n := ctx.rebase id base
  have rem : Vector env w n (fun s => (qr s).2) :=
    ⟨(Vector.remainder divide ctx ha hb).cap,Fast.input.right.right⟩
  let r := fun s => guardResult (lc (qr s).2)
  have pre : Fast env w (fun s => resultTree T.bit (r s)) := guard_fast nctx (rem.lc nctx)
  have after : Fast (fun u : ResultInput r => .pair (env u.1.1) (.bit u.1.2)) (fun u => w u.1.1)
      (fun u => resultTree denseTree (if u.1.2 then .invalid else .ok (qr u.1.1).1)) := by
    let flag := fun u : ResultInput r => u.1.2
    have bit : Fast (fun u : ResultInput r => .pair (env u.1.1) (.bit u.1.2)) (fun u => w u.1.1)
        (fun u => .bit (flag u)) := Fast.input.right
    apply Fast.split bit
    · refine (Fast.const (.pair (.tag 2) .nil)).output_eq ?_
      intro u
      have yes : u.1.1.2=true := u.2
      simp only [yes,ite_true,resultTree]
    · have data : Fast (fun u : {u : ResultInput r // flag u=false} => .pair (env u.1.1.1) (.bit u.1.1.2))
          (fun u => w u.1.1.1) (fun u => denseTree (qr u.1.1.1).1) := Fast.input.left.right.left
      exact (Fast.ok_tree (fun _ => denseTree) data).output_eq (fun u => by
        have no : u.1.1.2=false := u.2
        simp only [no,Bool.false_eq_true,ite_false])
  exact ((divide ctx ha hb).let_pair (Fast.result_bind (fun _ => T.bit) (fun _ => denseTree) pre after)).output_eq
    (fun s => congrArg (resultTree denseTree) (exact_via_guard (a s) (b s)).symm)

abbrev QuotientInput {S : Type} {n : S → ℕ} (a b : ∀ s, Dense (ZMod (n s))) :=
  ResultInput (fun s => BitCantorDenseEuclid.exactDivide (a s) (b s))

theorem exact_payload {S : Type} {e : S → T} {w n : S → ℕ} {a b : ∀ s, Dense (ZMod (n s))}
    (ha : Vector e w n a) (hb : Vector e w n b) :
    Vector (fun u : QuotientInput a b => .pair (e u.1.1) (denseTree u.1.2)) (fun u => w u.1.1)
      (fun u => n u.1.1) (fun u => u.1.2) := by
  obtain ⟨A,wa⟩ := ha.cap
  obtain ⟨B,wb⟩ := hb.cap
  exact ⟨⟨divisionWidth (max A B),fun u => exact_divide_width ((wa _).trans (le_max_left _ _))
    ((wb _).trans (le_max_right _ _)) u.2⟩,Fast.input.right⟩

theorem exact_bind {S : Type} {e : S → T} {w n : S → ℕ}
    {a b : ∀ s, Dense (ZMod (n s))} {A : S → Type}
    {k : ∀ s, Dense (ZMod (n s)) → Result (A s)} (enc : ∀ s, A s → T)
    (divide : DenseDivisionFast) (ctx : Modulus e w n) (ha : Vector e w n a) (hb : Vector e w n b)
    (next : Fast (fun u : QuotientInput a b => .pair (e u.1.1) (denseTree u.1.2)) (fun u => w u.1.1)
      (fun u => resultTree (enc u.1.1) (k u.1.1 u.1.2))) :
    Fast e w (fun s => resultTree (enc s) ((BitCantorDenseEuclid.exactDivide (a s) (b s)).bind (k s))) :=
  Fast.result_bind (fun _ => denseTree) enc (exact_divide_fast divide ctx ha hb) next

end BitYPre
