module

public import BitYAffineFirst
public import BitYPreCoeff

@[expose] public section

/-! The contribution of rank decoding and all retries is polynomial in
the bit width, allowed retry count and the tester's per-candidate bound.
The input suffix can be arbitrarily long. -/
namespace BitYAffine
open BitXCode BitYCost BitYPre BitYCoin KalaiExactCoin BitYFeasible
open BitNumericalRationalSetup (first width affine)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

variable {S : Type} {e : S → T} {w k n l u : S → ℕ} {f : S → ℕ → Option ℕ}
  {bits : S → List Bool}

abbrev Draw (k : S → ℕ) := (s : S) × Word (k s)
def rank (a : Draw k) := value (k a.1) a.2
def frame (e : S → T) (k : S → ℕ) (a : Draw k) : T := .pair (num (rank a)) (e a.1)

theorem fast (kn : Num e w k) (ks : Small w k) (nn : Num e w n) (ns : Small w n)
    (b : Fast e w (fun s => .bits (bits s)))
    (step : Fast (frame e k) (fun a => w a.1)
      (fun a => packetAnswer num (f a.1 (rank a)))) :
    Fast e w (fun s => packetScanTree num (first (k s) (f s) (n s) (bits s))) := by
  obtain ⟨p,_,hp,ep⟩ := kn.fast
  obtain ⟨q,_,hq,eq⟩ := nn.fast
  obtain ⟨z,_,hz,ez⟩ := b
  let B := fun s => (w s+2)^BitYSeed.exp step
  have sb : Small w B := (Small.scale.add (.const 2)).pow _
  have feeBound : Small w (fun s => fee (k s) (n s) (B s)) := by
    unfold fee price
    exact (((((ks.mul (((Small.const 15).mul ks.bits).add (.const 50))).add (.const 11)).add
      ((Small.const 30).mul ks)).add ((Small.const 15).mul ns.bits)).add sb).add (.const 130)
  let loop := scan (BitYSeed.body step)
  refine ⟨.app (.mk (.literal loop) (.mk p .arg)) (.mk q z),_,
    ((((hp.add hq).add hz).add (ns.mul feeBound)).add (.const 30)),?_⟩
  intro s c
  have run := counted (k s) (f s) (BitYSeed.body step) (e s) (B s)
    (fun a t => BitYSeed.priced step ⟨s,a⟩ t) (n s) (bits s)
  exact (Within.app (Within.mk .literal ((ep s c).mk .arg)) ((eq s c).mk (ez s c)) run).mono
    (by omega)

theorem word_size (m : ℕ) (a : Word m) : (value m a).size ≤ m := by
  apply Nat.size_le.mpr
  induction m with
  | zero => simp [value]
  | succ m ih =>
    obtain ⟨b,x⟩ := a
    specialize ih x
    cases b <;> simp [value,pow_succ] <;> omega

theorem params (lo : Num e w l) (hi : Num e w u) (h : ∀ s, k s = width (l s) (u s)) :
    Num (frame e k) (fun a => w a.1) (fun a => l a.1) ∧
    Num (frame e k) (fun a => w a.1) (fun a => u a.1) ∧
    Num (frame e k) (fun a => w a.1) rank := by
  have a : Fast (frame e k) (fun a => w a.1) (fun a => e a.1) :=
    Fast.right (x:=fun a => num (rank a)) Fast.input
  refine ⟨lo.bind _ a,hi.bind _ a,?_,Fast.left (y:=fun a => e a.1) Fast.input⟩
  refine (((hi.sub lo).sub (.const 1)).width.pull (fun a : Draw k => a.1)).mono ?_
  intro x
  have bound := word_size (k x.1) x.2
  exact bound.trans (h x.1).le

end BitYAffine
#print axioms BitYAffine.fast
