module

public import BitYPreEuclid

@[expose] public section

/-! The two guarded Bézout invocations for genus-two composition. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense mul)
open BitCantorDenseEuclid (BezoutDense euclid threeBezout)

variable {S : Type} {e : S → T} {w n : S → ℕ}

def tripleTree {n : ℕ} (v : BezoutDense n × Dense (ZMod n)) : T :=
  .pair (bezoutTree v.1) (denseTree v.2)

def tripleFinish {n : ℕ} (h k : BezoutDense n) : BezoutDense n × Dense (ZMod n) :=
  (⟨k.d,mul k.s h.s,mul k.s h.t⟩,k.t)

theorem euclid_caps {a b : ∀ s, Dense (ZMod (n s))} (f g : ℕ)
    (wa : ∀ s, (a s).length≤f) (wb : ∀ s, (b s).length≤g) (fuel : ℕ) :
    ∀ s (q : BezoutDense (n s)), euclid fuel (a s) (b s)=.ok q →
      q.d.length≤bezoutWidth fuel (max f g) ∧ q.s.length≤bezoutWidth fuel (max f g) ∧
        q.t.length≤bezoutWidth fuel (max f g) :=
  fun s _ h => euclid_width ((wa s).trans (le_max_left _ _)) ((wb s).trans (le_max_right _ _)) fuel h

theorem three_fast {a b c : ∀ s, Dense (ZMod (n s))} (divide : DenseDivisionFast) (ctx : Modulus e w n)
    (p : Vector e w n a) (q : Vector e w n b) (sum : Vector e w n c) :
    Fast e w (fun s => resultTree tripleTree (threeBezout (a s) (b s) (c s))) := by
  let r := fun s => euclid 4 (a s) (b s)
  let src := fun u : ResultInput r => u.1.1
  let env := fun u : ResultInput r => T.pair (e (src u)) (bezoutTree u.1.2)
  have first : Fast e w (fun s => resultTree bezoutTree (r s)) := euclid_fast divide 4 ctx p q
  have base : Fast env (w ∘ src) (e ∘ src) := Fast.input.left
  have m := ctx.rebase src base
  have v := sum.rebase src base
  obtain ⟨A,wA⟩ := p.cap
  obtain ⟨B,wB⟩ := q.cap
  let C := bezoutWidth 4 (max A B)
  have caps (u : ResultInput r) := euclid_caps A B wA wB 4 _ _ u.2
  have d : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.d) :=
    ⟨⟨C,fun u => (caps u).1⟩,Fast.input.right.left⟩
  have s : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.s) :=
    ⟨⟨C,fun u => (caps u).2.1⟩,Fast.input.right.right.left⟩
  have t : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.t) :=
    ⟨⟨C,fun u => (caps u).2.2⟩,Fast.input.right.right.right⟩
  let rr := fun u : ResultInput r => euclid 4 u.1.2.d (c (src u))
  have second : Fast env (w ∘ src) (fun u => resultTree bezoutTree (rr u)) := euclid_fast divide 4 m d v
  have step : Fast env (w ∘ src) (fun u => resultTree tripleTree ((rr u).bind fun k => .ok (tripleFinish u.1.2 k))) := by
    apply Fast.result_bind (fun _ => bezoutTree) (fun _ => tripleTree) second
    let ix := fun x : ResultInput rr => x.1.1
    let D := fun x : ResultInput rr => T.pair (env (ix x)) (bezoutTree x.1.2)
    have old : Fast D (w ∘ src ∘ ix) (env ∘ ix) := Fast.input.left
    have stable := m.rebase ix old
    have hS := s.rebase ix old
    have hT := t.rebase ix old
    obtain ⟨F,wF⟩ := v.cap
    let E := bezoutWidth 4 (max C F)
    have fits (x : ResultInput rr) := euclid_caps C F (fun u => (caps u).1) wF 4 _ _ x.2
    have kd : Vector D (w ∘ src ∘ ix) (n ∘ src ∘ ix) (fun x => x.1.2.d) :=
      ⟨⟨E,fun x => (fits x).1⟩,Fast.input.right.left⟩
    have ks : Vector D (w ∘ src ∘ ix) (n ∘ src ∘ ix) (fun x => x.1.2.s) :=
      ⟨⟨E,fun x => (fits x).2.1⟩,Fast.input.right.right.left⟩
    have kt : Vector D (w ∘ src ∘ ix) (n ∘ src ∘ ix) (fun x => x.1.2.t) :=
      ⟨⟨E,fun x => (fits x).2.2⟩,Fast.input.right.right.right⟩
    have left := Vector.mul stable ks hS
    have right := Vector.mul stable ks hT
    exact Fast.ok_tree (fun _ => tripleTree) ((kd.fast.pair (left.fast.pair right.fast)).pair kt.fast)
  exact Fast.result_bind (fun _ => bezoutTree) (fun _ => tripleTree) first step

def tripleWidth (A B C : ℕ) : ℕ :=
  let f := bezoutWidth 4 (max A B)
  f+bezoutWidth 4 (max f C)

theorem three_width {n A B C : ℕ} {a b c : Dense (ZMod n)} {z : BezoutDense n × Dense (ZMod n)}
    (wa : a.length≤A) (wb : b.length≤B) (wc : c.length≤C) (h : threeBezout a b c=.ok z) :
    z.1.d.length≤tripleWidth A B C ∧ z.1.s.length≤tripleWidth A B C ∧
      z.1.t.length≤tripleWidth A B C ∧ z.2.length≤tripleWidth A B C := by
  unfold threeBezout at h
  obtain ⟨v,vr,rest⟩ := bind_ok h
  obtain ⟨u,ur,last⟩ := bind_ok rest
  obtain ⟨vd,vs,vt⟩ := euclid_width (wa.trans (le_max_left A B)) (wb.trans (le_max_right A B)) 4 vr
  obtain ⟨ud,us,ut⟩ := euclid_width (vd.trans (le_max_left _ C)) (wc.trans (le_max_right _ C)) 4 ur
  rw [← Result.ok.inj last]
  have one := dense_mul_length u.s v.s
  have two := dense_mul_length u.s v.t
  dsimp only [tripleWidth]
  exact ⟨by omega,by omega,by omega,by omega⟩

end BitYPre
