module

public import BitYAffineCandidate
public import BitYSetupScreen

@[expose] public section

/-! Bind a successful rank to its continuation. Exhaustion and rejection
are distinct results, both with their exact source semantics. -/
namespace BitYAffine
open BitXCode BitYCost BitYPre BitYFeasible
open BitNumericalRationalSetup (first width affine)
open BitYSetup.Field.Guard (failed factor pass)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

abbrev Reply := Option (Option ℕ × List Bool)
def done (y : T) (xs : List Bool) := T.pair (.pair y (.bits xs)) .nil
def route (r : Reply) (next : ℕ → List Bool → T) : T :=
  match r with
  | none => .nil
  | some (none,t) => done failed t
  | some (some a,t) => next a t

structure Hit {S : Type} (r : S → Reply) where
  s : S
  a : ℕ
  t : List Bool
  seen : r s = some (some a,t)

variable {S : Type} {e : S → T} {w x y : S → ℕ} {r : S → Reply}

def recv (q : T) : T :=
  let val := T.fst (.fst .arg)
  let rest := T.snd (.fst .arg)
  .branch .arg (.literal .nil)
    (.branch val (.mk (.mk (.literal failed) rest) (.literal .nil))
      (.app (.lam q) (.mk (.fst .outer) (.mk (.fst val) rest))))

def incoming (e : S → T) (r : S → Reply) (z : Hit r) :=
  T.pair (e z.s) (.pair (num z.a) (.bits z.t))

theorem join {f : S → ℕ → List Bool → T}
    (a : Fast e w (fun s => packetScanTree num (r s)))
    (b : Fast (incoming e r) (fun z => w z.s) (fun z => f z.s z.a z.t)) :
    Fast e w (fun s => route (r s) (f s)) := by
  obtain ⟨p,_,hp,run⟩ := a
  obtain ⟨q,_,⟨j,hq⟩,go⟩ := b
  refine ⟨.app (.lam (recv q)) p,_,(hp.add ((Small.scale.add (.const 2)).pow j)).add (.const 40),?_⟩
  intro s ρ
  have eval := run s ρ
  dsimp only at eval ⊢
  cases out : r s with
  | none =>
    rw [out] at eval
    exact (Within.app .lam eval (.no .arg .literal)).mono (by omega)
  | some z =>
    obtain ⟨a,t⟩ := z
    cases a with
    | none =>
      rw [out] at eval
      exact (Within.app .lam eval (.yes .arg (.no Within.arg.left.left
        (.mk (.mk .literal Within.arg.left.right) .literal)))).mono (by omega)
    | some v =>
      rw [out] at eval
      let h : Hit r := ⟨s,v,t,out⟩
      have lim : _ ≤ (w s+2)^j := hq h
      exact (Within.app .lam eval (.yes .arg (.yes Within.arg.left.left
        (.app .lam (.mk Within.outer.left (.mk Within.arg.left.left.left Within.arg.left.right))
          (go h _))))).mono (by omega)

theorem bounded (l u n : ℕ) (test : ℕ → Bool) (bits t : List Bool) (j : ℕ)
    (h : first (width l u) (fun i => (affine l u i).filter test) n bits = some (some j,t)) :
    j ≤ u := by
  induction n generalizing bits with
  | zero => cases h
  | succ n ih =>
    rw [first] at h
    cases got : KalaiExactCoin.readWord (width l u) bits with
    | none => rw [got] at h; cases h
    | some z =>
      obtain ⟨a,b⟩ := z
      rw [got] at h
      dsimp only [Option.bind,affine] at h
      generalize hi : KalaiExactCoin.value (width l u) a = j' at h
      by_cases lt : j' < u-l
      · rw [ite_eq_left lt] at h
        cases btest : test (l+1+j') with
        | false =>
          simp only [Option.filter, btest, Bool.false_eq_true, ↓reduceIte] at h
          exact ih b h
        | true =>
          simp only [Option.filter, btest, ↓reduceIte] at h
          cases h
          omega
      · rw [ite_eq_right lt] at h
        exact ih b h

theorem access (h : ∀ z : Hit r, z.a ≤ x z.s) (bound : Small w (fun s => (x s).size)) :
    Fast (incoming e r) (fun z => w z.s) (fun z => e z.s) ∧
    Num (incoming e r) (fun z => w z.s) (fun z => z.a) ∧
    Fast (incoming e r) (fun z => w z.s) (fun z => .bits z.t) := by
  have base : Fast (incoming e r) (fun z => w z.s) (fun z => .pair (num z.a) (.bits z.t)) :=
    Fast.right (x:=fun z => e z.s) Fast.input
  exact ⟨Fast.left (y:=fun z => .pair (num z.a) (.bits z.t)) Fast.input,
    ⟨(bound.pull Hit.s).mono (fun z => Nat.size_le_size (h z)),base.left⟩,base.right⟩

theorem rem (u : Num e w x) (v : Num e w y) : Num e w (fun s => x s % y s) := by
  refine ⟨u.width.mono (fun s => Nat.size_le_size (Nat.mod_le _ _)),?_⟩
  obtain ⟨p,_,hp,h⟩ := u.fast
  obtain ⟨q,_,hq,k⟩ := v.fast
  have fee : Small w (fun s => BitYArithmetic.divCost (x s) (y s)+31) := by
    unfold BitYArithmetic.divCost
    exact (u.width.mul (((Small.const 159).mul (v.width.mono fun _ => min_le_right _ _)).add (.const 192))).add (.const 31)
  exact ⟨.app (.app modCode p) q,_,(hp.add hq).add fee,fun s t => mod_apply (h s t) (k s t)⟩

theorem branch {P : S → Prop} [∀ s, Decidable (P s)] {a b : S → T}
    (c : Fast e w (fun s => .bit (decide (P s)))) (u : Fast e w a) (v : Fast e w b) :
    Fast e w (fun s => if P s then a s else b s) := by
  obtain ⟨p,_,hp,h⟩ := c
  obtain ⟨q,_,hq,k⟩ := u
  obtain ⟨z,_,hr,l⟩ := v
  refine ⟨.branch p z q,_,(hp.add (hr.max hq)).add (.const 1),?_⟩
  intro s t
  simpa only [decide_eq_true_eq] using bool_branch (h s t) (l s t) (k s t)

end BitYAffine
#print axioms BitYAffine.join
