module

public import BitYPreExactDivide

@[expose] public section

/-! The guarded dense Bézout recursion. A fixed number of rounds is
specialized into the tree before receiving its modulus and input vectors. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense scale sub mul)
open BitCantorDenseEuclid (BezoutDense)
open BitCantorDenseDegree (zero)
open BitCantorDenseDivision (divMod)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def bezoutTree {n : ℕ} (a : BezoutDense n) : T :=
  .pair (denseTree a.d) (.pair (denseTree a.s) (denseTree a.t))

def normCase {n : ℕ} (a : Dense (ZMod n) × ZMod n) : BezoutDense n := ⟨a.1,[a.2],[]⟩

def euclidStep {n : ℕ} (z : ZMod n) (q : Dense (ZMod n)) (a : BezoutDense n) : BezoutDense n :=
  ⟨a.d,a.t,scale z (sub a.s (mul a.t q))⟩

variable {S : Type} {e : S → T} {w n : S → ℕ}

theorem norm_base_fast {a : ∀ s, Dense (ZMod (n s))} (ctx : Modulus e w n) (p : Vector e w n a) :
    Fast e w (fun s => resultTree bezoutTree ((BitCantorDenseEuclid.normalize (a s)).bind (fun x => .ok (normCase x)))) := by
  let r := fun s => BitCantorDenseEuclid.normalize (a s)
  have first : Fast e w (fun s => resultTree normalizeTree (r s)) := normalize_fast ctx p
  have next : Fast (fun u : ResultInput r => .pair (e u.1.1) (normalizeTree u.1.2)) (fun u => w u.1.1)
      (fun u => resultTree bezoutTree (.ok (normCase u.1.2))) := by
    let env := fun u : ResultInput r => T.pair (e u.1.1) (normalizeTree u.1.2)
    have q : Fast env (fun u => w u.1.1) (fun u : ResultInput r => denseTree u.1.2.1) := Fast.input.right.left
    have c : Fast env (fun u => w u.1.1) (fun u : ResultInput r => residue (n u.1.1) u.1.2.2) := Fast.input.right.right
    exact Fast.ok_tree (fun _ => bezoutTree) (q.pair ((c.pair (Fast.const .nil)).pair (Fast.const .nil)))
  exact Fast.result_bind (fun _ => normalizeTree) (fun _ => bezoutTree) first next

theorem euclid_continue_fast {z : ∀ s, ZMod (n s)} {q : ∀ s, Dense (ZMod (n s))}
    {r : ∀ s, Result (BezoutDense (n s))} (ctx : Modulus e w n)
    (last : Coeff e w n z) (quot : Vector e w n q)
    (pre : Fast e w (fun s => resultTree bezoutTree (r s))) {C : ℕ}
    (fits : ∀ s h, r s=.ok h → h.d.length≤C ∧ h.s.length≤C ∧ h.t.length≤C) :
    Fast e w (fun s => resultTree bezoutTree ((r s).bind fun a => .ok (euclidStep (z s) (q s) a))) := by
  apply Fast.result_bind (fun _ => bezoutTree) (fun _ => bezoutTree) pre
  let src := fun u : ResultInput r => u.1.1
  let env := fun u : ResultInput r => T.pair (e (src u)) (bezoutTree u.1.2)
  have base : Fast env (w ∘ src) (e ∘ src) := Fast.input.left
  have c := ctx.rebase src base
  have q₀ := quot.rebase src base
  have z₀ : Coeff env (w ∘ src) (n ∘ src) (fun u => z (src u)) := ⟨Fast.bind src base last.fast⟩
  have d : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.d) :=
    ⟨⟨C,fun u => (fits _ _ u.2).1⟩,Fast.input.right.left⟩
  have s : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.s) :=
    ⟨⟨C,fun u => (fits _ _ u.2).2.1⟩,Fast.input.right.right.left⟩
  have t : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.t) :=
    ⟨⟨C,fun u => (fits _ _ u.2).2.2⟩,Fast.input.right.right.right⟩
  have next := Vector.scale c z₀ (Vector.sub c s (Vector.mul c t q₀))
  exact Fast.ok_tree (fun _ => bezoutTree) (d.fast.pair (t.fast.pair next.fast))

theorem euclid_fast (divide : DenseDivisionFast) (fuel : ℕ) :
    ∀ {S : Type} {e : S → T} {w n : S → ℕ} {a b : ∀ s, Dense (ZMod (n s))},
      Modulus e w n → Vector e w n a → Vector e w n b →
      Fast e w (fun s => resultTree bezoutTree (BitCantorDenseEuclid.euclid fuel (a s) (b s))) := by
  induction fuel with
  | zero =>
    intro S e w n a b ctx p q
    exact Fast.const (.pair (.tag 2) .nil)
  | succ fuel ih =>
    intro S e w n a b ctx p q
    let r := fun s => BitCantorDenseEuclid.normalize (b s)
    let src := fun u : ResultInput r => u.1.1
    let env := fun u : ResultInput r => T.pair (e (src u)) (normalizeTree u.1.2)
    let main := fun s (z : Dense (ZMod (n s)) × ZMod (n s)) =>
      if zero z.1 then (BitCantorDenseEuclid.normalize (a s)).bind (fun x => .ok (normCase x)) else
        let qr := divMod (a s) z.1
        (BitCantorDenseEuclid.euclid fuel z.1 qr.2).bind (fun x => .ok (euclidStep z.2 qr.1 x))
    let cont := fun (u : ResultInput r) => main (src u) u.1.2
    have first : Fast e w (fun s => resultTree normalizeTree (r s)) := normalize_fast ctx q
    have base : Fast env (w ∘ src) (e ∘ src) := Fast.input.left
    have m := ctx.rebase src base
    have f := p.rebase src base
    obtain ⟨Q,hQ⟩ := q.cap
    have g : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.1) :=
      ⟨⟨Q,fun u => (normalize_width u.2).trans (hQ _)⟩,Fast.input.right.left⟩
    have zi : Coeff env (w ∘ src) (n ∘ src) (fun u => u.1.2.2) := ⟨Fast.input.right.right⟩
    have next : Fast env (w ∘ src) (fun u => resultTree bezoutTree (cont u)) := by
      apply Fast.split (Vector.zero_test m g)
      · let idx := fun u : {u : ResultInput r // zero u.1.2.1=true} => u.1
        have done := norm_base_fast (m.pull idx) (f.pull idx)
        exact done.output_eq (fun u => by have hz := u.2; simp only [cont,main,hz,ite_true]; rfl)
      · let idx := fun u : {u : ResultInput r // zero u.1.2.1=false} => u.1
        let df := fun s => divMod (a (src (idx s))) (idx s).1.2.1
        let e₁ := fun s => T.pair (env (idx s)) (.pair (denseTree (df s).1) (denseTree (df s).2))
        have m₀ := m.pull idx
        have f₀ := f.pull idx
        have g₀ := g.pull idx
        have e₀ : Fast e₁ (w ∘ src ∘ idx) (env ∘ idx) := Fast.input.left
        have m₁ := m₀.rebase id e₀
        have g₁ := g₀.rebase id e₀
        have q₁ : Vector e₁ (w ∘ src ∘ idx) (n ∘ src ∘ idx) (fun s => (df s).1) :=
          ⟨(Vector.quotient divide m₀ f₀ g₀).cap,Fast.input.right.left⟩
        have r₁ : Vector e₁ (w ∘ src ∘ idx) (n ∘ src ∘ idx) (fun s => (df s).2) :=
          ⟨(Vector.remainder divide m₀ f₀ g₀).cap,Fast.input.right.right⟩
        have z₁ : Coeff e₁ (w ∘ src ∘ idx) (n ∘ src ∘ idx) (fun s => (idx s).1.2.2) :=
          ⟨Fast.bind id e₀ (zi.pull idx).fast⟩
        obtain ⟨G,wG⟩ := g₁.cap
        obtain ⟨R,wR⟩ := r₁.cap
        have loop := ih m₁ g₁ r₁
        have work := euclid_continue_fast m₁ z₁ q₁ loop (C := bezoutWidth fuel (max G R))
          (fun s t h => euclid_width ((wG s).trans (le_max_left _ _)) ((wR s).trans (le_max_right _ _)) _ h)
        exact ((divide m₀ f₀ g₀).let_pair work).output_eq (fun u => by
          have hz := u.2
          simp only [cont,main,hz,Bool.false_eq_true,ite_false]
          rfl)
    change Fast e w (fun s => resultTree bezoutTree ((r s).bind (main s)))
    exact Fast.result_bind (fun _ => normalizeTree) (fun _ => bezoutTree) first next

end BitYPre
