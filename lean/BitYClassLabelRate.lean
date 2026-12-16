module

public import BitYClassLabel
public import BitYPrivateClassBudgetRate

@[expose] public section

/-! Scale and label generation are uniform on all finite histories. -/
namespace BitYClassLabel
open BitYBackend Filter
open KalaiOuterAcceptance (scale)
open KalaiClassLaw (cap)
open KalaiBinaryClassCursor (rectangles)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
variable {X : ℕ→Type} {w : Cost X}

theorem row_bound (k : ℕ) :
    (rectangles k).length ≤ (k+1)*(k+1) := by
  have lim (xs : List ℕ) : (xs.flatMap fun i => BitYClassGrid.row k i (List.range (k+1))).length ≤
      xs.length*(k+1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have w : (BitYClassGrid.row k i (List.range (k+1))).length ≤ k+1 := by
        unfold BitYClassGrid.row
        rw [List.length_map]
        exact List.length_filter_le _ _ |>.trans (le_of_eq List.length_range)
      omega
  have h := lim (List.range (k+1))
  rw [List.length_range] at h
  exact h

theorem root_rate (h : Rate 0 w) :
    Rate 0 (fun N x => BitYMetadata.rootFee (w N x)) := by
  have c := Rate.c (X:=X)
  have d := ((h.add (c 3)).left (((c 160).left h).add (c 300))).add ((c 100).left h)
  exact (h.add (c 1)).left (d.add (c 200))

theorem count_rate : Rate (X:=X) 0 (fun N _ => (rectangles (scale N)).length) := by
  have k := (BitYPrivate.class_scale_rate (X:=X)).add (Rate.c 1)
  exact (k.left k).mono (Eventually.of_forall fun N _ => row_bound _)

theorem setup_rate : Rate (X:=X) 0 (fun N _ => setup (scale N)) := by
  have c := Rate.c (X:=X)
  have s := BitYPrivate.class_scale_rate (X:=X)
  have n := s.add (c 1)
  have r := (n.left (((c 30).left n.size).add (c 36))).add (c 7)
  have l := (n.left (((c 220).left s.size).add (c 220))).add (c 10)
  have g := (n.left (l.add (c 40))).add (c 5)
  have a := ((r.add g).add ((c 15).left s.size)).add (c 160)
  have t := count_rate (X:=X)
  have len := (t.left (((c 15).left t.size).add (c 16))).add (c 6)
  exact (a.add len).add (c 80)

theorem clog_rate (h : Rate 0 (fun N x => (w N x).size)) :
    Rate 0 (fun N x => Nat.clog 2 (w N x)) :=
  h.mono (Eventually.of_forall fun N x =>
    (Nat.clog_le_iff_le_pow (by decide : 1<(2:ℕ))).mpr (Nat.lt_size_self _).le)

theorem index_rate {m b : Cost X} (h : Rate 0 (fun N x => (m N x).size)) (t : Rate 0 b) :
    Rate 0 (fun N x => BitYClassIndex.price (m N x) (b N x)) := by
  have c := Rate.c (X:=X)
  have k := clog_rate h
  have rd := (k.left (((c 15).left k.size).add (c 50))).add (c 11)
  have d := (rd.add ((c 30).left k)).add (c 60)
  have u := ((d.add ((c 38).left h)).add ((c 15).left t.size)).add (c 160)
  have f := (t.left u).add (c 10)
  exact ((f.add (root_rate h)).add ((c 30).left h)).add (c 120)

theorem price_rate (k : ℕ) :
    Rate (X:=X) 0 (fun N _ => price (scale N) (drawLimits N (raw k N)).blocks) := by
  have t := count_rate (X:=X)
  have a := t.left (((Rate.c 15).left t.size).add (Rate.c 30))
  have h := index_rate (m:=fun N _ => (rectangles (scale N)).length) t.size (BitYPrivate.raw_draw_block_rate k)
  exact (h.add a).add (Rate.c 500)
end
end BitYClassLabel
#print axioms BitYClassLabel.price_rate
