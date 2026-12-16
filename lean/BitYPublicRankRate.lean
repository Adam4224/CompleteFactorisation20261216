module

public import BitYPublicRankCall
public import BitYPublicRankPrice

@[expose] public section

/-! Polynomial degree uniform across all decoded coordinates, including
out-of-range ranks. The digit count for the selected answer's numeric
fee is recorded separately from the execution price of each callback. -/
noncomputable section
namespace BitYPublic
open BitYFeasible (Small)
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
open BitPrivateBudgetedRank (width floorUnitPrice)
open BitYFlagLaunch (unitFee_small width_small)

namespace Floor.Rank
open BitPrivateStripDecodePrice (decode debitLimit decode_bound)
def chosen (x : Input) := (decoded x).1.getD (0,0)

theorem point_size : Small size (fun x => (chosen x).1.size + (chosen x).2.size) := by
  have choice := result_fast
  have pre := prefix_fast arg_q arg_M arg_V arg_Q arg_r arg_s choice.1
  have b := (start_fast arg_V).add choice.1
  have z := residue_fast arg_q arg_M arg_V arg_Q arg_r arg_s b (arg_h.sub pre.1)
  refine (z.width.add b.width).mono ?_
  intro x
  unfold chosen decoded decode
  dsimp only
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem debit_size : Small size (fun x => (decoded x).2) := by
  let c := Small.const (w:=size)
  have len : Small size (fun x => (PhysicalStripPrefix.length x.V).size) :=
    (Small.scale.add (c 2)).mono len_width
  have d : Small size (fun x => (x.Q*x.q).size) :=
    (arg_Q.width.add arg_q.width).mono (fun _ => BitYArithmetic.size_mul _ _)
  have sum := ((len.add (c 2)).mul (((c 8).mul d).add (c 13))).add (c 2)
  exact sum.mono (fun x => decode_bound x.q x.M x.V x.Q x.r x.s x.h)

end Floor.Rank

namespace Transaction
open Floor.Rank (size chosen decode_fast exponent)
open Arguments (rationalPrice algebraicPrice dividePrice)

variable {S A : Type} {w f g : S → ℕ}

theorem along {u b : A → ℕ} (h : Small u b) (a : S → A)
    (ha : Small w (fun s => u (a s))) : Small w (fun s => b (a s)) := by
  obtain ⟨k,c⟩ := h
  exact ((ha.add (.const 2)).pow k).mono fun _ => c _

theorem divide_small (a : Small w f) :
    Small w (fun s => dividePrice (f s)) := by
  let c := Small.const (w:=w)
  exact ((c 2).mul (a.mul (((c 159).mul a).add (c 192)))).add (c 250)

structure Sample where
  p : Request
  W : ℕ
  K : ℕ
  L : ℕ
  bits : List Bool
namespace Sample

def scale (x : Sample) := size x.p.data + x.p.d + x.W + x.K + x.L + (x.p.selected x.bits).1.size
def point (x : Sample) := chosen x.p.data
def total (x : Sample) := x.p.work x.W x.K x.L x.bits

theorem data_size : Small scale (fun x => size x.p.data) :=
  Small.scale.mono (by intro x; unfold scale; omega)
theorem strip_size : Small scale (fun x => Floor.Strip.size x.p.s) :=
  data_size.mono (by intro x; exact Nat.le_add_right _ _)

theorem arguments : Small scale (fun x => x.p.argPrice x.W x.K) := by
  let c := Small.const (w:=scale)
  have coord := along Floor.Rank.point_size (fun x : Sample => x.p.data) data_size
  have u : Small scale (fun x => x.p.s.r.size) :=
    strip_size.mono (by intro x; unfold Floor.Strip.size; omega)
  have v : Small scale (fun x => x.p.s.Q.size) :=
    strip_size.mono (by intro x; unfold Floor.Strip.size; omega)
  have a : Small scale (fun x => x.point.1.size) := coord.mono fun _ => Nat.le_add_right _ _
  have b : Small scale (fun x => x.point.2.size) := coord.mono fun _ => Nat.le_add_left _ _
  have d : Small scale (fun x => x.p.d) := Small.scale.mono (by intro x; unfold scale; omega)
  have s : Small scale Sample.W := Small.scale.mono (by intro x; unfold scale; omega)
  have k : Small scale Sample.K := Small.scale.mono (by intro x; unfold scale; omega)
  have mul := (u.mul (((c 64).mul b).add (c 60))).add (v.mul (((c 64).mul a).add (c 60)))
  have sub := (mul.add ((c 15).mul (u.add b))).add ((c 106).mul (v.add a))
  have rat := (sub.add (divide_small (u.add b))).add (c 180)
  have norm := ((((((d.add s).add k).add a).add b).add (c 2)).pow Norm.exponent).add (c 23)
  have n := ((s.add ((d.mul a).add (c 1))).add ((d.mul b).add (c 1))).add (d.add (c 1))
  have alg := (norm.add (divide_small n)).add (c 36)
  have full : Small scale (fun x => x.p.localPrice x.W x.K x.point) := (rat.add alg).add (c 900)
  refine full.mono ?_
  intro x
  unfold Request.argPrice point Floor.Rank.chosen
  change _ ≤ x.p.localPrice _ _ (x.p.out.1.getD (0,0))
  cases x.p.out.1 with
  | none => exact Nat.zero_le _
  | some v => exact le_rfl

theorem small : Small scale total := by
  let c := Small.const (w:=scale)
  have d := along Floor.Rank.debit_size (fun x : Sample => x.p.data) data_size
  have u := unitFee_small (s:=fun x : Sample => x.p.s) strip_size
  have w := width_small (s:=fun x : Sample => x.p.s) strip_size
  have floor := (c 64).mul (((c 16).mul (w.add (c 1))).pow 2)
  have mul := floor.bits.mul (((c 64).mul d.bits).add (c 60))
  have a := (((data_size.add (c 2)).pow (exponent decode_fast)).add (c 80)).add u
  have l : Small scale Sample.L := Small.scale.mono (by intro x; unfold scale; omega)
  have h : Small scale (fun x => (x.p.selected x.bits).1.size) :=
    Small.scale.mono (by intro x; unfold scale; omega)
  have base := ((a.add mul).add arguments).add l
  exact ((base.add ((c 15).mul (floor.mul d).bits)).add ((c 64).mul h)).add (c 1400)

end Sample
end Transaction
end BitYPublic
#print axioms BitYPublic.Transaction.Sample.small
