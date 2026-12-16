module

public import BitYPublicMounted
public import BitYPublicPivotRate

@[expose] public section

/-! The multiplicity in this operational bound comes from the actual
binary retry driver. Its candidate term multiplies only the child cost,
so any fixed number of recursive levels preserves the same rate. -/
noncomputable section
namespace BitYPublic.Mounted
open Filter BitYBackend BitYPivot
open LateAuxiliarySchedule (base charge)
open BitAuxiliaryNumberSchedule (mount)
open RoutedSourceTransaction (algebraicCap candidateCap)
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
variable {X : ℕ → Type} {k : ℕ} (late : 15≤k)
  {tick own W K : Cost X}

theorem prime_rate (w : Rate 0 W) :
    Rate 0 (fun N x => primeCost (W N x)) :=
  (Rate.c _).left ((w.add (Rate.c 1)).pow 8)

theorem gate_rate (t : Rate 0 tick) (w : Rate 0 W) (h : Rate (charge k) K) :
    Rate (charge k) (fun N x => gateCost (tick N x) (W N x) (K N x)) := by
  have c := Rate.c (X:=X)
  have d := fun n => (c n).widen h.sign
  have u := (h.add (((c 15).left t.size).widen h.sign)).add
    (((c 64).left (h.add (d 50)).size).widen h.sign)
  have v := (u.add (t.widen h.sign)).add (((c 76).left w).widen h.sign)
  exact (v.add ((prime_rate w).widen h.sign)).add (d 400)

include late
theorem frame_rate (t : Rate 0 tick) (o : Rate 0 own) (h : Rate (charge k) K) :
    Rate (charge k) (fun N x => frameCost N (tick N x) (mount k N).inverse (own N x) (K N x)) := by
  have c := Rate.c (X:=X)
  have d := fun n => (c n).widen h.sign
  have s := Rate.bits (X:=X)
  have inv := inverse_rate late X
  have rep : Rate 0 (fun N (_ : X N) => FifthPrintedRawQuota.repeats N) :=
    (((c 2).left s).add (c 7)).mono
      (Eventually.of_forall fun _ _ => AuxiliaryPrintedWork.repeatsUpper _)
  have cand := (c 128).left rep
  have alg := ((c 4096).left inv).right rep
  have raw := ((c 4096).left (cand.add rep)).left inv
  have kid := cand.left ((s.add (c 1)).left h)
  have z := (raw.right (o.add t)).add kid
  have m := ((((z.add raw).add alg).add (cand.widen h.sign)).add (t.widen h.sign)).add (d 1)
  have p := ((s.left (((c 159).left s).add (c 192))).add ((c 38).left s)).add (c 200)
  have overhead := (((c 2).left p).add ((c 1000).left m.size)).add (c 2000)
  have clock := (((raw.right (o.add overhead)).add kid).add (d 50)).add (d 42)
  have quota := (c 3).left (((s.add inv.size).add (c 2)).pow quotaPower)
  have u := (((o.add quota).widen h.sign).add clock).add (((c 30).left t.size).widen h.sign)
  have v := (u.add (((c 64).left z.size).widen h.sign)).add
    (((c 64).left ((t.widen h.sign).add z).size).widen h.sign)
  exact ((v.add (((c 2).left t).widen h.sign)).add z).add (d 550)

theorem tree_rate (t : Rate 0 tick) (o : Rate 0 own) (w : Rate 0 W) (depth : ℕ) :
    Rate (charge k) (fun N x =>
      treeCost N (tick N x) (mount k N).inverse (W N x) (own N x) depth) := by
  have c := Rate.c (X:=X)
  have sign := (charge_pos late).le
  have d := fun n => (c n).widen sign
  induction depth with
  | zero => exact d 30
  | succ dep h =>
    have u := (h.add (((c 15).left t.size).widen sign)).add
      (((c 64).left (h.add (d 50)).size).widen sign)
    have v := (u.add (t.widen sign)).add (((c 76).left w).widen sign)
    exact (v.add (frame_rate late t o (gate_rate t w h))).add (d 400)

theorem source_rate (t : Rate 0 tick) (o : Rate 0 own) (w : Rate 0 W) (depth : ℕ) :
    Rate (charge k) (fun N x =>
      sourceCost N (tick N x) (mount k N).inverse (W N x) (own N x) depth) := by
  have h := tree_rate late t o w depth
  have c := Rate.c (X:=X)
  have u := ((t.add ((c 76).left w)).add (prime_rate w)).widen h.sign
  have z := frame_rate late t o (gate_rate t w h)
  exact ((u.add z).add ((c 300).widen h.sign)).add ((c 240).widen h.sign)

end BitYPublic.Mounted
#print axioms BitYPublic.Mounted.source_rate
