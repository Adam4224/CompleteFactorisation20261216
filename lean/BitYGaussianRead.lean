module

public import BitYAffineFast

@[expose] public section

/-! Bind a numerical word to a charged continuation. The suffix length
does not occur in the bound. -/
namespace BitYGaussian
open BitXCode BitYFeasible BitYCoin BitYCost KalaiExactCoin
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
variable {S : Type} {w k : S → ℕ} {e : S → T} {xs : S → List Bool}

structure Draw (k : S → ℕ) where
  s : S
  a : Word (k s)
  t : List Bool

def frame (e : S → T) (k : S → ℕ) (z : Draw k) :=
  T.pair (e z.s) (.pair (num (value (k z.s) z.a)) (.bits z.t))

def feed (q : T) : T :=
  let rank := T.app (.lam (.app (.lam decodeLoop) (.mk .arg (.literal .nil)))) (.fst (.fst .arg))
  .branch .arg (.literal .nil)
    (.app (.lam q) (.mk (.fst .outer) (.mk rank (.snd (.fst .arg)))))

def route (k : S → ℕ) (xs : S → List Bool) (f : S → ℕ → List Bool → T) (s : S) :=
  match readWord (k s) (xs s) with
  | none => T.nil
  | some (a,t) => f s (value (k s) a) t

theorem read {f : S → ℕ → List Bool → T} (n : Num e w k) (low : Small w k)
    (b : Fast e w (fun s => .bits (xs s)))
    (next : Fast (frame e k) (fun z => w z.s) (fun z => f z.s (value (k z.s) z.a) z.t)) :
    Fast e w (route k xs f) := by
  obtain ⟨p,_,hp,ep⟩ := n.fast
  obtain ⟨q,_,hq,eq⟩ := b
  obtain ⟨r,_,⟨m,hm⟩,er⟩ := next
  have a : Small w (fun s => price (k s)) :=
    (low.mul (((Small.const 15).mul low.bits).add (.const 50))).add (.const 11)
  have fee := ((((hp.add hq).add a).add ((Small.const 30).mul low)).add
    ((Small.scale.add (.const 2)).pow m)).add (.const 55)
  refine ⟨.app (.lam (feed r)) (.app (.lam loop) (.mk p q)),_,fee,?_⟩
  intro s c
  let ρ := T.pair (e s) c
  have run := Within.app .lam ((ep s c).mk (eq s c)) (read_loop (k s) (xs s) ρ)
  unfold route
  cases got : readWord (k s) (xs s) with
  | none =>
    rw [got] at run
    exact (Within.app .lam run (.no .arg .literal)).mono (by omega)
  | some z =>
    obtain ⟨v,t⟩ := z
    rw [got] at run
    let env := T.pair (output (k s) (some (v,t))) (.pair (feed r) ρ)
    have row : Within .arg env (.pair (.pair (digits (k s) v) (.bits t)) .nil) 2 := Within.arg
    have val := Within.app .lam row.left.left (decode_count (k s) v _)
    let y : Draw k := ⟨s,v,t⟩
    have lim : _ ≤ (w s+2)^m := hm y
    exact (Within.app .lam run (.yes row (.app .lam
      (.mk Within.outer.left (val.mk row.left.right)) (er y _)))).mono (by omega)

theorem data (e : S → T) (h : Small w k) :
    Fast (frame e k) (fun z => w z.s) (fun z => e z.s) ∧
    Num (frame e k) (fun z => w z.s) (fun z => value (k z.s) z.a) ∧
    Fast (frame e k) (fun z => w z.s) (fun z => .bits z.t) := by
  have a : Fast (frame e k) (fun z => w z.s) (fun z =>
      .pair (e z.s) (.pair (num (value (k z.s) z.a)) (.bits z.t))) := Fast.input
  exact ⟨a.left,⟨(h.pull Draw.s).mono (fun z => BitYAffine.word_size _ _),a.right.left⟩,a.right.right⟩

end BitYGaussian
#print axioms BitYGaussian.read
