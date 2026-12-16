module

public import BitYPublicPivot

@[expose] public section

/-! Clock conversion for the concrete curried queue and field scan
using the same reached log and field family as the source debit. -/
noncomputable section
namespace BitYPublic.Pivot
open Filter BitYBackend BitYPivot LateAuxiliarySchedule
open BitAuxiliaryNumberSchedule (mount)
open BitAuxiliaryQuotation (quote)
open BitAuxiliaryPaidMounted (sourceAllowance)
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
variable {k : ℕ} {u v w : Cost (Request k)} (late : 15 ≤ k)
include late

theorem total_rate (hu : Rate 0 u) (hv : Rate (charge k) v) (hw : Rate (charge k) w) :
    Rate (base k+charge k) (fun N (x : Request k N) =>
      price x.fields x.m (u N x) (v N x) (w N x) x.requests.length) := by
  have c := Rate.c (X:=Request k)
  have m : Rate 0 (fun _ (x : Request k _) => x.m) :=
    (Request.width late).mono (Eventually.of_forall fun _ x => by
      letI := x.nz
      unfold Request.size BitPublicPivotDebit.localWidth
      dsimp only
      omega)
  have s : Rate 0 (fun _ (x : Request k _) => x.fields) :=
    Rate.bits.mono (Eventually.of_forall fun _ x => x.fields_eq.le)
  have b := Request.request_rate late
  have cols := s.widen hv.sign
  have charge' := hu.widen hv.sign
  have per := ((hv.add (((c 15).left m.size).widen hv.sign)).add
    (((c 15).left (m.add (c 1)).size).widen hv.sign)).add ((c 400).widen hv.sign)
  have lim := s.left (charge'.add hw)
  have row := ((((c 200).left (lim.add cols).size).widen hv.sign).add per).add
    ((c 300).widen hv.sign)
  have bill := ((s.left row).add ((c 20).widen hv.sign)).add ((c 23).widen hv.sign)
  have primes := ((c 1).widen hv.sign).add bill
  have outer := (((((c 200).left (b.mul (charge'.add lim)).size).widen hv.sign).add
    primes).add ((c 300).widen hv.sign))
  have total := b.mul outer
  exact ((total.add ((c 20).widen total.sign)).add ((c 25).widen total.sign)).add
    ((c 21).widen total.sign)

theorem reached (hu : Rate 0 u) (hv : Rate (charge k) v) :
    Rate (base k+charge k) (fun N (x : Request k N) =>
      price x.fields x.m (u N x) (v N x)
        (sourceAllowance (u N x) N (mount k N) (quote (u N x) N (mount k N))) x.requests.length) :=
  total_rate late hu hv (source_rate late hu)

end BitYPublic.Pivot
#print axioms BitYPublic.Pivot.reached
