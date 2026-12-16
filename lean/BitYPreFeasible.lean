module

public import BitYPreDenseLead
public import BitYPreScalarControl
public import BitYFeasibleNat

@[expose] public section

/-! Compose polynomial-size visit bounds on fixed-width dense coefficient
lists. Failed guarded operations return their tag before the continuation. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense)

variable {S U : Type} {e : S → T} {w n : S → ℕ}

theorem _root_.BitYFeasible.Fast.output_eq {x y : S → T} (h : Fast e w x) (eq : ∀ s, x s=y s) :
    Fast e w y := funext eq ▸ h

theorem _root_.BitYFeasible.Fast.pull {x : S → T} (h : Fast e w x) (r : U → S) :
    Fast (e ∘ r) (w ∘ r) (x ∘ r) := by
  obtain ⟨p,f,s,h⟩ := h
  exact ⟨p,f ∘ r,s.pull r,fun u ρ => h (r u) ρ⟩

theorem _root_.BitYFeasible.Fast.split {test : S → Bool} {y : S → T}
    (a : Fast e w (fun s => .bit (test s)))
    (yes : Fast (fun s : {s // test s=true} => e s.1) (fun s => w s.1) (fun s => y s.1))
    (no : Fast (fun s : {s // test s=false} => e s.1) (fun s => w s.1) (fun s => y s.1)) :
    Fast e w y := by
  obtain ⟨p,f,pBound,h⟩ := a
  obtain ⟨q,_,⟨j,qBound⟩,good⟩ := yes
  obtain ⟨r,_,⟨k,rBound⟩,bad⟩ := no
  let ideal : S → ℕ := fun s => (w s+2)^j+(w s+2)^k
  have size : Small w ideal := ((Small.scale.add (.const 2)).pow j).add ((Small.scale.add (.const 2)).pow k)
  refine ⟨.branch p r q,_,(pBound.add size).add (.const 1),?_⟩
  intro s ρ
  have verdict := h s ρ
  dsimp only at verdict
  cases seen : test s with
  | false =>
    rw [seen] at verdict
    exact (Within.no verdict (bad ⟨s,seen⟩ ρ)).mono (by have := rBound ⟨s,seen⟩; dsimp [ideal] at *; omega)
  | true =>
    rw [seen] at verdict
    exact (Within.yes verdict (good ⟨s,seen⟩ ρ)).mono (by have := qBound ⟨s,seen⟩; dsimp [ideal] at *; omega)

def ResultInput {A : S → Type} (r : ∀ s, Result (A s)) :=
  {sx : (s : S) × A s // r sx.1=.ok sx.2}

def resultRecv (body : T) : T := .branch (.fst .arg)
  (.app (.lam body) (.mk (.fst .outer) (.fst (.snd .arg)))) .arg

theorem _root_.BitYFeasible.Fast.result_bind {A B : S → Type} {r : ∀ s, Result (A s)} {k : ∀ s, A s → Result (B s)}
    (a : ∀ s, A s → T) (b : ∀ s, B s → T)
    (prev : Fast e w (fun s => resultTree (a s) (r s)))
    (next : Fast (fun t : ResultInput r => .pair (e t.1.1) (a t.1.1 t.1.2)) (fun t => w t.1.1)
      (fun t => resultTree (b t.1.1) (k t.1.1 t.1.2))) :
    Fast e w (fun s => resultTree (b s) ((r s).bind (k s))) := by
  obtain ⟨p,f,pBound,run⟩ := prev
  obtain ⟨q,_,⟨j,qBound⟩,go⟩ := next
  let bound : S → ℕ := fun s => (w s+2)^j
  have small : Small w bound := (Small.scale.add (.const 2)).pow _
  refine ⟨.app (.lam (resultRecv q)) p,_,(pBound.add small).add (.const 25),?_⟩
  intro s ρ
  have eval := run s ρ
  dsimp only at eval ⊢
  cases out : r s with
  | invalid =>
    rw [out] at eval
    refine (Within.app Within.lam eval (Within.yes Within.arg.left Within.arg)).mono ?_
    omega
  | factor d =>
    rw [out] at eval
    refine (Within.app Within.lam eval (Within.yes Within.arg.left Within.arg)).mono ?_
    omega
  | ok x =>
    rw [out] at eval
    have receipt := go ⟨⟨s,x⟩,out⟩
    let env := T.pair (resultTree (a s) (.ok x)) (.pair (resultRecv q) (.pair (e s) ρ))
    have input : Within (.mk (.fst .outer) (.fst (.snd .arg))) env (.pair (e s) (a s x)) 9 :=
      Within.mk Within.outer.left Within.arg.right.left
    have work := Within.app Within.lam input (receipt _)
    have fee : _ ≤ bound s := qBound ⟨⟨s,x⟩,out⟩
    refine (Within.app Within.lam eval (Within.no Within.arg.left work)).mono ?_
    omega

structure Modulus (e : S → T) (w n : S → ℕ) : Prop where
  large : ∀ s, 1<n s
  num : Num e w n

structure Coeff (e : S → T) (w n : S → ℕ) (a : ∀ s, ZMod (n s)) : Prop where
  fast : Fast e w (fun s => residue (n s) (a s))

structure Vector (e : S → T) (w n : S → ℕ) (a : ∀ s, Dense (ZMod (n s))) : Prop where
  cap : ∃ c, ∀ s, (a s).length≤c
  fast : Fast e w (fun s => denseTree (a s))

theorem Modulus.pull (h : Modulus e w n) (r : U → S) : Modulus (e ∘ r) (w ∘ r) (n ∘ r) :=
  ⟨fun s => h.large _,⟨h.num.width.pull r, h.num.fast.pull r⟩⟩

theorem Modulus.rebase {f : U → T} (h : Modulus e w n) (r : U → S)
    (in₀ : Fast f (w ∘ r) (e ∘ r)) : Modulus f (w ∘ r) (n ∘ r) :=
  ⟨fun s => h.large (r s),h.num.bind r in₀⟩

theorem Vector.pull {a : ∀ s, Dense (ZMod (n s))} (h : Vector e w n a) (r : U → S) :
    Vector (e ∘ r) (w ∘ r) (n ∘ r) (fun u => a (r u)) := by
  obtain ⟨c,cap⟩ := h.cap
  exact ⟨⟨c,fun u => cap _⟩,h.fast.pull r⟩

theorem Vector.rebase {f : U → T} {a : ∀ s, Dense (ZMod (n s))} (h : Vector e w n a) (r : U → S)
    (in₀ : Fast f (w ∘ r) (e ∘ r)) : Vector f (w ∘ r) (n ∘ r) (fun u => a (r u)) := by
  obtain ⟨c,cap⟩ := h.cap
  exact ⟨⟨c,fun u => cap _⟩,in₀.bind r h.fast⟩

theorem denseUnitSmall (h : Small w (fun s => (n s).size)) : Small w (fun s => denseUnitCost (n s)) := by
  unfold denseUnitCost residueBasicCost
  exact ((Small.const 700).mul ((h.add (.const 1)).pow 2)).add (.const 90)

theorem denseLeadSmall (h : Small w (fun s => (n s).size)) (c : ℕ) :
    Small w (fun s => denseLeadRound (n s) c) := by
  unfold denseLeadRound residueBasicCost
  exact (((Small.const 700).mul ((h.add (.const 1)).pow 2)).add (.const (15*c))).add (.const 90)

theorem Vector.nil : Vector e w n (fun _ => []) :=
  ⟨⟨0,fun _ => le_rfl⟩,Fast.const .nil⟩

theorem Vector.cons {a : ∀ s, ZMod (n s)} {b : ∀ s, Dense (ZMod (n s))}
    (ha : Coeff e w n a) (hb : Vector e w n b) : Vector e w n (fun s => a s::b s) := by
  obtain ⟨c,hc⟩ := hb.cap
  exact ⟨⟨c+1,fun s => Nat.succ_le_succ (hc s)⟩,ha.fast.pair hb.fast⟩

end BitYPre
