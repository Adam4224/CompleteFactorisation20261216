module

public import BitYReconstructRecover
public import BitYReconstructAnswerGuard

@[expose] public section

/-! The three nested scans add fixed per-attempt overheads. None of
their search volumes appear in the multiplier on the source debit. -/
namespace BitYReconstruct
open BitYFeasible (Small)
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

theorem recover_paid : Recovers recoverCode recoverWork := @recover_counted

theorem recoverWork_small : Small id recoverWork := by
  have b : Small id (fun n : ℕ => n) := Small.scale
  have c := Small.const (w:=@id ℕ)
  have fee := (c 1000).mul ((b.add (c 1)).pow 2)
  have loop := ((c 80).mul b).add (c 100)
  have word := ((fee.add (c 300)).add loop).add (c 100)
  have mul := (c 3).mul word
  have target := ((fee.add mul).add ((c 160).mul b)).add (c 1400)
  have lift := ((c 10).mul fee).add ((c 10000).mul (b.add (c 1)))
  have bill := (lift.add ((c 2000).mul b)).add (c 10000)
  have iter := (bill.add ((c 240).mul b)).add (c 300)
  have one := ((iter.add (c 100)).add ((c 2000).mul b)).add (c 10000)
  have seed := ((((one.add one).add mul).add word).add ((c 1000).mul b)).add (c 1000)
  have attempt := ((seed.add ((c 2).mul fee)).add ((c 1000).mul b)).add (c 2000)
  have scan {f : ℕ → ℕ} (h : Small id f) : Small id (fun n => scanWork n (f n)) :=
    (h.add ((c 240).mul b)).add (c 240)
  have inner := (scan (attempt.add (c 25))).add (c 30)
  have outer := (scan inner).add (c 30)
  exact ((((scan outer).add target).add fee).add ((c 1000).mul b)).add (c 9000)

theorem recoverWork_mono : Monotone recoverWork := by
  intro a b h
  unfold recoverWork targetWork seedTriplesWork tripleWork tripleOuter tripleInner tripleLeaf scanWork
    attemptWork seedWork seedCore branchRunWork checkRunWork branchRunCore checkRunCore iterateWork
    liftBilling liftWork multiplyWork wordWork itemWork loopOver feeBook
  gcongr

end BitYReconstruct
#print axioms BitYReconstruct.recover_paid
#print axioms BitYReconstruct.recoverWork_mono
#print axioms BitYReconstruct.recoverWork_small
