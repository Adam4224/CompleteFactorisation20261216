module

public import BitYScalarFold
public import BitYBackendFinish

@[expose] public section

/-! The scalar fold pays linear list work times a rate-zero allowance,
and a rate-zero arithmetic tail. -/
namespace BitYScalar
open Filter BitYBackend
open BitYPre (residueBasicCost)
open BitPublicBackendReserve (selectPrice selectWidth)
open LiteralSelectedRows (absolute)
open LateAuxiliarySchedule (base)

set_option maxRecDepth 20000
set_option maxHeartbeats 2800000

noncomputable def foldFactor (N start len rows width : ℕ) :=
  selectStep 0 rows width + (15*len.size+18+productUnit N) +
  (N.size+(0:ℕ).size+start.size+len.size+(selectPrice 0 rows width).size+2)^foldTailExp +
  28100

theorem fold_paid {N start len rows width B : ℕ} (hl : len≤B) (hr : rows≤B) :
    foldPrice N 0 start len rows width + 65 ≤ foldFactor N start len rows width*(B+1) := by
  let step := selectStep 0 rows width
  let scan := 15*len.size+18+productUnit N
  let tail := (N.size+(0:ℕ).size+start.size+len.size+(selectPrice 0 rows width).size+2)^foldTailExp
  change rows*step+ (len*scan+tail+1000)+3000*((0:ℕ).size+3)^2+65≤
    (step+scan+tail+28100)*(B+1)
  have a : rows*step≤step*(B+1) := by
    rw [Nat.mul_comm step (B+1)]
    exact Nat.mul_le_mul_right step (by omega)
  have b : len*scan≤scan*(B+1) := by
    rw [Nat.mul_comm scan (B+1)]
    exact Nat.mul_le_mul_right scan (by omega)
  have c := Nat.le_mul_of_pos_right tail (Nat.succ_pos B)
  have d : 1000+3000*((0:ℕ).size+3)^2+65≤28100*(B+1) :=
    (show 1000+3000*((0:ℕ).size+3)^2+65≤28100 by decide).trans
      (Nat.le_mul_of_pos_right 28100 (Nat.succ_pos B))
  calc
    _ = rows*step + len*scan + tail + (1000+3000*((0:ℕ).size+3)^2+65) := by omega
    _ ≤ step*(B+1)+scan*(B+1)+tail*(B+1)+28100*(B+1) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d
    _ = _ := by simp only [Nat.add_mul]

theorem factor_rate {X : ℕ→Type} {a : ℝ} {start len rows width : Cost X}
    (s : Rate 0 (fun N x => (start N x).size)) (l : Rate a len) (r : Rate a rows)
    (w : Rate 0 width) :
    Rate 0 (fun N x => foldFactor N (start N x) (len N x) (rows N x) (width N x)) := by
  have c := Rate.c (X:=X)
  have fee : Rate a (fun N x => selectPrice 0 (rows N x) (width N x)) :=
    ((c 1).widen r.sign).add (r.right ((c 32).left (((c 2).left w).add (c 1))))
  have t := (c 2000).left ((((c (32*(0+1)).size).add w).add (c 1)).pow 2)
  have step := ((t.add ((c 200).left w)).add ((c 80).left fee.size)).add (c 700)
  have product := ((c 700).left ((Rate.bits.add (c 1)).pow 2)).add (c 60)
  have scan := (((c 15).left l.size).add (c 18)).add product
  have arith := (((((Rate.bits.add (c (0:ℕ).size)).add s).add l.size).add fee.size).add (c 2)).pow foldTailExp
  exact ((step.add scan).add arith).add (c 28100)

theorem fold_rate {X : ℕ→Type} {a : ℝ} {start len rows width : Cost X}
    (s : Rate 0 (fun N x => (start N x).size)) (l : Rate a len) (r : Rate a rows)
    (w : Rate 0 width) :
    Rate a (fun N x => foldPrice N 0 (start N x) (len N x) (rows N x) (width N x)) := by
  have c := Rate.c (X:=X)
  have fee : Rate a (fun N x => selectPrice 0 (rows N x) (width N x)) :=
    ((c 1).widen r.sign).add (r.right ((c 32).left (((c 2).left w).add (c 1))))
  have t := (c 2000).left ((((c (32*(0+1)).size).add w).add (c 1)).pow 2)
  have step := ((t.add ((c 200).left w)).add ((c 80).left fee.size)).add (c 700)
  have product := ((c 700).left ((Rate.bits.add (c 1)).pow 2)).add (c 60)
  have scan := l.right ((((c 15).left l.size).add (c 18)).add product)
  have arith := (((((Rate.bits.add (c (0:ℕ).size)).add s).add l.size).add fee.size).add (c 2)).pow foldTailExp
  exact ((r.right step).add ((scan.add (arith.widen r.sign)).add ((c 1000).widen r.sign))).add
    ((c (3000*((0:ℕ).size+3)^2)).widen r.sign)

theorem final_fold_rate {k : ℕ} (late : 15≤k)
    (start : Rate 0 (fun N (z : Final k N) => z.start.size)) :
    Rate (2*base k) (fun N (z : Final k N) =>
      foldPrice N 0 z.start (absolute z.call.archive z.call.ids).length z.scalars.length
        (selectWidth z.call.archive z.scalars)) := by
  have rows := (Final.raw_rate late).mono (g:=fun N (z : Final k N) => z.scalars.length)
    (Eventually.of_forall fun _ z => z.count)
  have width := (Final.raw_rate late).size.mono
    (g:=fun N (z : Final k N) => selectWidth z.call.archive z.scalars)
    (Eventually.of_forall fun _ z => scalar_width _ _ z.indices)
  have len := (Final.ids late).mono (g:=fun N (z : Final k N) => (absolute z.call.archive z.call.ids).length)
    (Eventually.of_forall (fun _ z => by
      unfold absolute
      exact (List.mergeSort_perm _ _).length_eq.le.trans (List.length_filterMap_le _ _)))
  refine fold_rate start (len.widen ?_) rows width
  have b := len.sign
  linarith

end BitYScalar

#print axioms BitYScalar.final_fold_rate
