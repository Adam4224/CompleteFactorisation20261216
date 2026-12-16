module

public import BitYMetadataSigned

@[expose] public section

/-! Uniform polynomial closure of a determinant computation under
a polynomial matrix dimension and uniformly feasible entries. -/
namespace BitYMetadata
open BitXCode BitYCost BitYFeasible BitXDet
variable {S : Type} {w d : S → ℕ} {e : S → T} {A : ∀ s, Square (d s)}

abbrev Cells (d : S → ℕ) := (s : S) × (Fin (d s) × Fin (d s))

def cellInput (e : S → T) (d : S → ℕ) (u : Cells d) :=
  T.pair (e u.1) (.pair (num u.2.1.val) (num u.2.2.val))

theorem cellBase (e : S → T) (d w : S → ℕ) :
    Fast (cellInput e d) (fun u => w u.1) (fun u => e u.1) :=
  Fast.left (y:=fun u => .pair (num u.2.1.val) (num u.2.2.val)) Fast.input

theorem cellI (e : S → T) (h : Small w d) :
    Num (cellInput e d) (fun u => w u.1) (fun u => u.2.1.val) :=
  Num.of_small ((h.pull (fun u : Cells d => u.1)).mono fun u => u.2.1.isLt.le)
    (Fast.left (y:=fun u => num u.2.2.val) (Fast.right (x:=fun u => e u.1) Fast.input))

theorem cellJ (e : S → T) (h : Small w d) :
    Num (cellInput e d) (fun u => w u.1) (fun u => u.2.2.val) :=
  Num.of_small ((h.pull (fun u : Cells d => u.1)).mono fun u => u.2.2.isLt.le)
    (Fast.right (x:=fun u => num u.2.1.val) (Fast.right (x:=fun u => e u.1) Fast.input))

theorem determinant_width {n B : ℕ} {M : Square n} (h : BitYBird.Width M B) :
    (BitIntegerProbeCursor.determinant n M).natAbs.size ≤ BitYBird.width n B := by
  rw [BitYDet.replaces]
  cases n with
  | zero =>
    rw [BitYDet.eval,Int.natAbs_one,Nat.size_one]
    unfold BitYBird.width
    omega
  | succ m =>
    rw [BitYDet.eval,BitYDet.rows_eq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,
      Int.natAbs_one,one_pow,one_mul]
    exact BitYBird.stage_width h m (by omega) 0 0

theorem det (len : Num e w d) (dim : Small w d)
    (entries : Signed (cellInput e d) (fun u => w u.1) (fun u => A u.1 u.2.1 u.2.2)) :
    Signed e w (fun s => BitIntegerProbeCursor.determinant (d s) (A s)) := by
  obtain ⟨a,ha⟩ := entries.width
  let B := fun s => (w s+2)^a
  have bound : Small w B := ⟨a,fun _ => le_rfl⟩
  have width (s : S) : BitYBird.Width (A s) (B s) := fun i j => ha ⟨s,i,j⟩
  refine ⟨?_,?_⟩
  · have small : Small w (fun s => BitYBird.width (d s) (B s)) :=
      (bound.add (.const 1)).add ((dim.mul (((Small.const 2).add dim).add
        (bound.add (.const 1)))).add (.const 1))
    exact small.mono fun s => determinant_width (width s)
  obtain ⟨p,_,⟨m,hp⟩,ep⟩ := entries.fast
  obtain ⟨q,_,hq,eq⟩ := len.fast
  let K := fun s => (w s+2)^m+16
  have k : Small w K := (Small.add (f:=fun s => (w s+2)^m) ⟨m,fun _ => le_rfl⟩ (.const 16))
  have fee := (Small.const 10000000).mul ((((dim.add bound).add k).add (.const 1)).pow 8)
  let callback := T.app (.lam p) (.mk (BitXCode.index 2) (.mk (BitXCode.index 1) .arg))
  refine ⟨.app (.app BitYBird.code q) (.lam (.lam callback)),_,(hq.add (.const 1)).add fee,?_⟩
  intro s c
  let fn := T.pair (.lam callback) (.pair (e s) c)
  have reader : BitYBird.Reader (A s) fn (K s) := by
    intro i
    refine ⟨.pair callback (.pair (num i.val) fn),Call.body (Within.lam.mono
      (by unfold K; omega)),?_⟩
    intro j
    let ρ := T.pair (num j.val) (.pair callback (.pair (num i.val) fn))
    have v := exact_cost (BitYTrie.frame_counted 2 (e s) (ρ:=ρ) rfl)
    have u := exact_cost (BitYTrie.frame_counted 1 (num i.val) (ρ:=ρ) rfl)
    have applied := Within.app Within.lam (v.mk (u.mk Within.arg))
      (ep ⟨s,i,j⟩ (.pair p ρ))
    have h := hp ⟨s,i,j⟩
    refine Call.body (applied.mono ?_)
    unfold K
    dsimp only at *
    omega
  exact (BitYBird.counted (eq s c) .lam reader (width s)).mono
    (Nat.add_le_add_left (BitYBird.price_bound _ _ _) _)

end BitYMetadata

set_option linter.hashCommand false in
#print axioms BitYMetadata.det
