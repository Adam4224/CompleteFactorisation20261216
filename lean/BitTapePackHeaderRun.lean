module

public import BitTapePackHeader
public import BitTapePackArchiveReach
public import BitTapePackBefore
public import BitTapePackMetrics

@[expose] public section

/-! One common quantitative envelope for the whole short packet,
including the two preliminary tokens issued before ranking. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYBackend (Final)
open BitPrivateInitializedSlot (raw)
open LateAuxiliarySchedule (base)
open Filter
noncomputable section
variable {k N M : ℕ} {z : Final k N} {ctx : T}

namespace Header
open Survey (target)
open Survey.Before (Info)

def args (z : Final k N) (ctx : T) : Args :=
  ⟨k,N,z.call.rows,z.call.chart.1,target z,raw k N,z.call.mark,z.start,ctx,
   Nat.pos_of_ne_zero z.call.nz.out⟩

def info (z : Final k N) (ctx : T) : Info := ⟨z.call.rows,target z,ctx⟩

def cover (M k N m n d r j : ℕ) :=
  20*(M + k + N.size + m.size + n.size + d + r.size + j + vars k + radix k N m +
    (m+r).size + (m+n).size + 10)

def allowance (M : ℕ) (z : Final k N) :=
  cover M k N z.call.rows z.call.chart.1 (target z) (raw k N) z.call.mark

theorem cover_bound (a : Args) (ctx : width a.ctx≤M) (start : a.start.size≤ a.N.size+3) :
    a.size ≤ cover M a.k a.N a.m a.n a.d a.raw a.j ∧
    (Info.mk a.m a.d a.ctx).size ≤ cover M a.k a.N a.m a.n a.d a.raw a.j := by
  have b := Genus.width_num
  have i := b a.start
  have h := b a.N
  have j := b a.k
  have l := b a.raw
  have q := b a.j
  have n := b a.n
  have m := b a.m
  have d := b a.d
  have low (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  have dl := low a.d
  have kl := low a.k
  have jl := low a.j
  simp only [Args.size,Args.h,Survey.state,TreeIO.pair_width,Args.rat,Args.w,Args.key,cover,
    Info.size,Info.h,Info.u,Emit.space]
  omega

theorem allowed (v : Valid z ctx M) :
    (args z ctx).size≤ allowance M z ∧ (info z ctx).size≤ allowance M z :=
  cover_bound (args z ctx) v.short v.start

theorem header_len (v : Valid z ctx M) : width (args z ctx).h ≤ allowance M z :=
  le_trans (show width (args z ctx).h ≤ (args z ctx).size by unfold Args.size;omega)
    (allowed v).1

def block (o : Op) := Once.block (fast o).code
def fee (o : Op) (B : ℕ) := Once.price (fast o).code ((fast o).fee B)

theorem exec (o : Op) (v : Valid z ctx M) :
    (block o).Exec (Once.bank (tape (args z ctx).h) [])
      (Once.bank (tape (args z ctx).h) (output o (args z ctx))) (fee o (allowance M z)) :=
  Once.exec (step o _ (allowed v).1)

theorem rate (late : 15≤k) {m : Cost (Final k)} (h : Rate 0 m) :
    Rate 0 (fun N z=> allowance (m N z) z) := by
  have a := Metrics.rows late
  have b := Metrics.cols late
  have t := Metrics.largest late
  have r := Final.raw_rate late
  have j := Metrics.marks late
  have first := ((((h.add (.c k)).add Rate.bits).add a.size).add b.size).add t
  have second := (((first.add r.size).add j).add (.c (vars k))).add (Metrics.rational late)
  exact (Rate.c 20).left (((second.add (Archive.key_rate late)).add (a.add b).size).add (.c 10))

theorem fee_rate {X : ℕ→Type} {m : Cost X} (o : Op) (h : Rate 0 m) :
    Rate 0 (fun N x=>fee o (m N x)) :=
  Once.price_rate _ ((fast o).fee_rate h)

end Header
end
end BitTape.Packing
#print axioms BitTape.Packing.Header.rate
