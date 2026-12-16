module

public import BitYPreNormalize
public import BitYPreScalarAdapter

@[expose] public section

namespace BitYPre

open BitXCode BitYFeasible BitCantorDenseCoefficients
open BitCantorDenseStep (Pair addPoint)

def pointTree {n : ℕ} (p : Pair n) : T := pairTree (denseTree p.u) (denseTree p.v)

theorem point_tree_repr {n : ℕ} (p : Pair n) : PairRel n p (pointTree p) :=
  ⟨dense_repr _,dense_repr _,trivial⟩

theorem result_tree_repr {n : ℕ} (p : GuardedCantorArithmetic.Result (Pair n)) :
    RResult (PairRel n) p (resultTree pointTree p) := by
  cases p with
  | ok h => exact ⟨rfl,point_tree_repr h,trivial⟩
  | factor d => exact ⟨rfl,rfl,trivial⟩
  | invalid => exact ⟨rfl,trivial⟩

structure AddInput where
  n : ℕ
  large : 1<n
  f : Dense (ZMod n)
  a : Pair n
  b : Pair n
  fSize : f.length≤7
  auSize : a.u.length≤3
  avSize : a.v.length≤2
  buSize : b.u.length≤3
  bvSize : b.v.length≤2

def AddInput.tree (s : AddInput) : T :=
  .pair (num s.n) (.pair (denseTree s.f) (.pair (pointTree s.a) (pointTree s.b)))

def AddInput.width (s : AddInput) : ℕ := s.n.size

theorem AddInput.modulus : Modulus AddInput.tree AddInput.width AddInput.n :=
  ⟨AddInput.large,⟨Small.scale,Fast.input.left⟩⟩

theorem AddInput.curve : Vector AddInput.tree AddInput.width AddInput.n AddInput.f :=
  ⟨⟨7,AddInput.fSize⟩,Fast.input.right.left⟩

theorem AddInput.au : Vector AddInput.tree AddInput.width AddInput.n (fun s => s.a.u) :=
  ⟨⟨3,AddInput.auSize⟩,Fast.input.right.right.left.left⟩

theorem AddInput.av : Vector AddInput.tree AddInput.width AddInput.n (fun s => s.a.v) :=
  ⟨⟨2,AddInput.avSize⟩,Fast.input.right.right.left.right.left⟩

theorem AddInput.bu : Vector AddInput.tree AddInput.width AddInput.n (fun s => s.b.u) :=
  ⟨⟨3,AddInput.buSize⟩,Fast.input.right.right.right.left⟩

theorem AddInput.bv : Vector AddInput.tree AddInput.width AddInput.n (fun s => s.b.v) :=
  ⟨⟨2,AddInput.bvSize⟩,Fast.input.right.right.right.right.left⟩

end BitYPre
