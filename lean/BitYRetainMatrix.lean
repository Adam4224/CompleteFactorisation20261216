module

public import BitYRetainHermite

@[expose] public section

/-! Encode a Gauss matrix by its two columns. Each step consumes a
stored matrix. Its four entries share one polynomial bound. -/
namespace BitYGauss
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open BitYMetadata (Signed)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {S U : Type} {e : S → T} {w : S → ℕ}

open EllipticGaussReduction EllipticReducedKronecker
open PrivateBoundedGauss
variable {q : S → Form} {b c : S → Basis}

def mat (B : Basis) : T :=
  .pair (.pair (integer B.x) (integer B.y)) (.pair (integer B.u) (integer B.v))

def measure (B : Basis) : ℕ :=
  B.x.natAbs.size + B.y.natAbs.size + B.u.natAbs.size + B.v.natAbs.size

structure BasisPlan (e : S → T) (w : S → ℕ) (b : S → Basis) : Prop where
  width : Small w (fun s => measure (b s))
  fast : Fast e w (fun s => mat (b s))

namespace BasisPlan

theorem build (x : Signed e w (fun s => (b s).x)) (y : Signed e w (fun s => (b s).y))
    (u : Signed e w (fun s => (b s).u)) (v : Signed e w (fun s => (b s).v)) :
    BasisPlan e w b :=
  ⟨((x.width.add y.width).add u.width).add v.width,
    (x.fast.pair y.fast).pair (u.fast.pair v.fast)⟩

theorem raw (h : BasisPlan e w b) :
    Fast e w (fun s => .pair (.pair (integer (b s).x) (integer (b s).y))
      (.pair (integer (b s).u) (integer (b s).v))) := h.fast

theorem x (h : BasisPlan e w b) : Signed e w (fun s => (b s).x) :=
  ⟨h.width.mono (fun _ => by unfold measure; omega),h.raw.left.left⟩

theorem y (h : BasisPlan e w b) : Signed e w (fun s => (b s).y) :=
  ⟨h.width.mono (fun _ => by unfold measure; omega),h.raw.left.right⟩

theorem u (h : BasisPlan e w b) : Signed e w (fun s => (b s).u) :=
  ⟨h.width.mono (fun _ => by unfold measure; omega),h.raw.right.left⟩

theorem v (h : BasisPlan e w b) : Signed e w (fun s => (b s).v) :=
  ⟨h.width.mono (fun _ => by unfold measure; omega),h.raw.right.right⟩

theorem unit : BasisPlan e w (fun _ => identity) :=
  build (.const 1) (.const 0) (.const 0) (.const 1)

theorem turn (h : BasisPlan e w b) : BasisPlan e w (fun s => quarter (b s)) :=
  build h.u h.v (negated h.x) (negated h.y)

theorem shearBy (h : BasisPlan e w b) {k : S → ℤ} (hk : Signed e w k) :
    BasisPlan e w (fun s => shear (b s) (k s)) :=
  build h.x h.y (h.u.add (hk.mul h.x)) (h.v.add (hk.mul h.y))

theorem choose {P : S → Prop} [∀ s, Decidable (P s)]
    (test : Fast e w (fun s => .bit (decide (P s)))) (yes : BasisPlan e w b)
    (no : BasisPlan e w c) : BasisPlan e w (fun s => if P s then b s else c s) := by
  refine ⟨(yes.width.max no.width).mono ?_,
    select (P:=P) (g:=mat) (x:=b) (y:=c) test yes.fast no.fast⟩
  intro s
  split <;> omega

theorem same (a : BasisPlan e w b) (h : ∀ s, b s = c s) : BasisPlan e w c :=
  funext h ▸ a

end BasisPlan

structure FormPlan (e : S → T) (w : S → ℕ) (q : S → Form) : Prop where
  a : Signed e w (fun s => (q s).1)
  b : Signed e w (fun s => (q s).2.1)
  c : Signed e w (fun s => (q s).2.2)

def triplet (q : Form) : T :=
  .pair (integer q.1) (.pair (integer q.2.1) (integer q.2.2))

namespace FormPlan

theorem fast (h : FormPlan e w q) : Fast e w (fun s => triplet (q s)) :=
  h.a.fast.pair (h.b.fast.pair h.c.fast)

theorem read {r : S → T} (h : FormPlan e w q)
    (p : Fast r w (fun s => triplet (q s))) : FormPlan r w q := by
  unfold triplet at p
  exact ⟨⟨h.a.width,p.left⟩,⟨h.b.width,p.right.left⟩,⟨h.c.width,p.right.right⟩⟩

theorem bind {r : U → T} (h : FormPlan e w q) (f : U → S)
    (p : Fast r (fun u => w (f u)) (fun u => e (f u))) :
    FormPlan r (fun u => w (f u)) (fun u => q (f u)) :=
  ⟨h.a.bind f p,h.b.bind f p,h.c.bind f p⟩

theorem eval (h : FormPlan e w q) {x y : S → ℤ} (hx : Signed e w x) (hy : Signed e w y) :
    Signed e w (fun s => value (q s) (x s) (y s)) := by
  have p := ((h.a.mul (hx.mul hx)).add ((h.b.mul hx).mul hy)).add (h.c.mul (hy.mul hy))
  simpa only [value,pow_two] using p

theorem left (h : FormPlan e w q) (p : BasisPlan e w b) :
    Signed e w (fun s => first (q s) (b s)) :=
  h.eval p.x p.y

theorem right (h : FormPlan e w q) (p : BasisPlan e w b) :
    Signed e w (fun s => second (q s) (b s)) :=
  h.eval p.u p.v

theorem middle (h : FormPlan e w q) (p : BasisPlan e w b) :
    Signed e w (fun s => mixed (q s) (b s)) := by
  have l := (((Signed.const 2).mul h.a).mul p.x).mul p.u
  have m := h.b.mul ((p.x.mul p.v).add (p.y.mul p.u))
  have r := (((Signed.const 2).mul h.c).mul p.y).mul p.v
  exact (l.add m).add r

theorem centered (h : FormPlan e w q) (p : BasisPlan e w b) :
    BasisPlan e w (fun s => center (q s) (b s)) := by
  have a := h.left p
  have k := quotient (((h.middle p).add a).sub (.const 1)) ((Signed.const 2).mul a)
  exact p.shearBy (negated k)

end FormPlan
end BitYGauss
#print axioms BitYGauss.FormPlan.centered
