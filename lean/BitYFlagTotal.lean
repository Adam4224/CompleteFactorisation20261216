module

public import BitYFlagFront

@[expose] public section

/-! All charged public-reader stages share the same input history.
In particular no product with a worst-case number of pivot searches
is needed after returning from the pivot queue. -/
namespace BitYFlagPublic
open Filter IntegerInputScales Real
open LateAuxiliarySchedule (base charge)
open BitYBackend (Rate Cost)
open BitYPublic
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000
noncomputable section
variable {X : ℕ→Type} {k N : ℕ} {j : Cost X}

theorem degrees (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ n m, n+2=FifthWindowCase.mainDegree N →
      m+2=LateAuxiliarySchedule.fieldDegree k N → n≤N.size ∧ m≤N.size := by
  filter_upwards [NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually
      (LateAuxiliaryExecutionArithmetic.auxDegree (by omega : 12≤k)).1.le] with N dm da
  intro n m dn du
  change 2*FifthWindowCase.mainDegree N ≤ N.size at dm
  change 2*LateAuxiliarySchedule.fieldDegree k N ≤ N.size at da
  omega

theorem budget_rate (late : 15≤k) (v : ∀ N,X N→Visit k N) (L : Cost X) (h : Rate 0 j) :
    Rate 0 (fun N x=>budget k N (v N x).n (v N x).m (L N x) (j N x)) := by
  have n : Rate 0 (fun N x=>(v N x).n) :=
    Rate.bits.mono ((degrees late).mono fun N e x=>(e _ _ (v N x).dn (v N x).dm).1)
  have m : Rate 0 (fun N x=>(v N x).m) :=
    Rate.bits.mono ((degrees late).mono fun N e x=>(e _ _ (v N x).dn (v N x).dm).2)
  have a := (((((Rate.c k).add Rate.bits).add n).add m).add h).add (Rate.c 2)
  have b := (a.pow (BitYSeed.exp BitYFlagMark.mark.fast)).add (Rate.c 6)
  exact ((bundle_rate L).add b).add (Rate.c 550)

theorem total_rate (late : 15≤k) (v : ∀ N,X N→Visit k N)
    {L K own M J : Cost X} (l : Rate 0 L) (h : Rate 0 K) (o : Rate 0 own)
    (f : Rate 0 M) (r : Rate 0 J) :
    Rate (base k+charge k) (fun N x=>(v N x).bill (L N x) (K N x) (Go.width k N)
      (own N x) ((k+1)^2) (M N x) (J N x)) := by
  have t := budget_rate late v L h
  have p := front late (fun N x=>(v N x).request) o f (l.add (Rate.c 12))
  have a := extra_rate late v r
  exact (((t.widen p.sign).add p).add (a.widen slack)).add ((Rate.c 250).widen p.sign)

end
end BitYFlagPublic
set_option linter.hashCommand false in
#print axioms BitYFlagPublic.total_rate
