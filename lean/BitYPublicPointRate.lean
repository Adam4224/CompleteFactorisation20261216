module

public import BitYPublicPoint
public import BitYPublicTransaction

@[expose] public section

/-! Uniform polynomial clock for point setup, guard, and fee update
on supported ranks. The selected answer already bounds the inner fee. -/
noncomputable section
namespace BitYPublic.Transaction
open BitYFeasible (Small)
open BitYBackend (Rate Cost)
open BitYArithmetic (primePrice primePrice_bound)
set_option maxHeartbeats 3000000
set_option maxRecDepth 28000

structure Run where
  p : Request
  bits : List Bool
  v : ℕ × ℕ
  hit : p.out.1 = some v

namespace Run
def scale (x : Run) :=
  Floor.Rank.size x.p.data + x.p.fee.size + x.p.N.size + (x.p.answer x.bits).1.size
def total (x : Run) := x.p.front x.v x.bits

theorem coordinates : Small scale (fun x => x.v.1.size+x.v.2.size) := by
  have data : Small scale (fun x => Floor.Rank.size x.p.data) :=
    Small.scale.mono (by intro x; unfold scale; omega)
  refine (along Floor.Rank.point_size (fun x : Run => x.p.data) data).mono ?_
  intro x
  have hit : Floor.Rank.chosen x.p.data=x.v := by
    change x.p.out.1.getD _ = x.v
    rw [x.hit]
    rfl
  rw [hit]

theorem selected (x : Run) : (x.p.atPoint x.v x.bits).1 ≤ (x.p.answer x.bits).1 := by
  have e := BitYFlagLaunch.selected_le x.p x.bits
  unfold Request.selected at e
  rw [x.hit] at e
  exact e

theorem small : Small scale total := by
  let c := Small.const (w:=scale)
  have a : Small scale (fun x => x.v.1.size) :=
    coordinates.mono fun _ => Nat.le_add_right _ _
  have b : Small scale (fun x => x.v.2.size) :=
    coordinates.mono fun _ => Nat.le_add_left _ _
  have w := a.max b
  have step := (w.mul (((c 159).mul w).add (c 192))).add (c 48)
  have gcd := ((coordinates.add (c 1)).mul step).add (c 20)
  have test : Small scale (fun x => primePrice x.v.2.size) :=
    ((c (1000000*(NativeLiteralPrimeTest.constant+NativeLiteralPrimeTest.constant.size+1))).mul
      ((b.add (c 1)).pow 8)).mono (fun x => primePrice_bound _)
  have guard := (test.add gcd).add (c 480)
  have f : Small scale (fun x => x.p.fee.size) := Small.scale.mono (by intro x; unfold scale; omega)
  have n : Small scale (fun x => x.p.N.size) := Small.scale.mono (by intro x; unfold scale; omega)
  have reply : Small scale (fun x => (x.p.atPoint x.v x.bits).1.size) :=
    Small.scale.mono (fun x => (Nat.size_le_size x.selected).trans (Nat.le_add_left _ _))
  have base := (guard.add ((c 15).mul f)).add ((c 64).mul reply)
  exact ((base.add ((c 38).mul n)).add ((c 15).mul n.bits)).add (c 2300)

end Run

def frontLimit (M : ℕ) := (M+2)^Classical.choose Run.small

theorem front_rate {X : ℕ → Type} {m : Cost X} (h : Rate 0 m) :
    Rate 0 (fun N x => frontLimit (m N x)) :=
  (h.add (Rate.c 2)).pow (Classical.choose Run.small)

theorem front_limit {M : ℕ} (p : Request) (bits : List Bool) (v : ℕ×ℕ)
    (hit : p.out.1 = some v)
    (h : Floor.Strip.size p.s + p.rank.size + p.fee.size + p.N.size + (p.answer bits).1.size ≤ M) :
    p.front v bits ≤ frontLimit M :=
  (Classical.choose_spec Run.small ⟨p,bits,v,hit⟩).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

end BitYPublic.Transaction
#print axioms BitYPublic.Transaction.front_limit
