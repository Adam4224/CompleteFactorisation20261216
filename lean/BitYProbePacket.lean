module

public import BitYProbePoly

@[expose] public section

/-! Polynomial costs for one entered trial, with the actual packed
address layout and dense factorization charges. We use the binary size
of the window endpoint, never the endpoint itself, in these estimates. -/
namespace BitYProbe.Poly
open BitProbeDenseClock BitProbeDenseFactor BitProbeDenseForest BitProbeDensePaid
open NativeProbeLiteralField (cycles)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
universe u
variable {ι : Type u} {b A d n w t r c : ι → ℕ}

theorem division (hn : Poly b n) : Poly b (fun i=>BitProbeDenseDivisionPrice.cap (n i)) :=
  (const 1000).mul ((hn.add (const 2)).pow 3)

theorem norm (hn : Poly b n) (hw : Poly b w) :
    Poly b (fun i=>normalization (n i) (w i)) :=
  (const 32).mul ((hn.add (((const 2).mul hw).add (const 3))).add (const 1))

theorem factor (hn : Poly b n) (hw : Poly b w) :
    Poly b (fun i=>factorCap (n i) (w i)) := by
  have euclid : Poly b (fun i=>euclidStep (n i) (w i)) :=
    (((const 32).mul ((hn.add hn).add (const 1))).add (hn.norm hw)).add hn.division
  have three := (const 3).mul hn
  have red : Poly b (fun i=>reduction (n i)) :=
    three.division.add ((const 32).mul ((three.add hn).add (const 1)))
  have prod : Poly b (fun i=>productCost (2*n i) (n i)) :=
    (const 32).mul (((((const 2).mul hn).add hn).add (const 1)).pow 2)
  have step : Poly b (fun i=>powStep (n i)) :=
    (red.add ((const 2).mul prod)).add (const 16)
  exact ((((hw.add (const 1)).mul step).add ((const 1).add (hn.mul euclid))).add
    (hn.norm hw)).add ((const 32).mul (((hn.add hn).add hn).add (const 1)))

theorem field (hd : Poly b d) (hr : Poly b r) (hn : Poly b n) (hw : Poly b w) :
    Poly b (fun i=>fieldCap (d i) (r i) (n i) (w i)) := by
  have cut : Poly b (fun i=>cutCap (n i) (w i)) :=
    ((hn.factor hw).add ((const 32).mul ((hn.add hn).add (const 1)))).add hn.division
  have access : Poly b (fun i=>BitProbeDenseNode.access (d i) (r i) (n i)) :=
    (((const 64).mul (hd.add (const 2))).mul (hr.add (const 1))).mul ((hd.add hn).add (const 2))
  have step : Poly b (fun i=>stepFee (n i)) := (const 64).mul (hn.add (const 1))
  have walk : Poly b (fun i=>walkCap (d i) (r i) (n i) (w i) (d i)) :=
    (const 1).add (hd.mul (((const 1).add (hr.mul (access.add cut))).add step))
  exact (((((const 32).mul (hn.add (const 1))).add (hn.norm hw)).add (hn.factor hw)).add step).add walk

theorem trial (hA : Poly b A) (hd : Poly b d) (hc : Poly b c) (ht : Poly b t) (hr : Poly b r) :
    Poly b (fun i=>cap (A i) (d i) (c i) (2^(t i^8)) (d i) (r i)) := by
  have hw := (ht.pow 8).size_pow
  have prime : Poly b (fun i=>primeCap (2^(t i^8))) :=
    (const _).mul ((hw.add (const 1)).pow 8)
  have fee : Poly b (fun i=>unitCost (A i) (c i) (2^(t i^8)) (d i) (r i)) :=
    ((const 64).mul ((((((hA.add hc).add hw).add hd).add hr.size).add (const 2)).pow 2)).pow 2
  have order : Poly b (fun i=>orderCharge (d i) (r i)) :=
    (const 128).mul (((hd.add (const 1)).pow 2).add (hr.add (const 1)))
  have roots : Poly b (fun i=>rootsCap (d i) (2^(t i^8)) (d i) (r i)) :=
    (hd.field hr ((hd.add hd).add (const 2)) hw).add order
  exact prime.add ((roots.add ((const 32).mul (hd.add (const 1)))).mul fee)

theorem bitCap (ht : Poly b t) (hd : Poly b d) (hr : Poly b r) :
    Poly b (fun i=>NativeProbePackedBits.bitCap (t i^8) (d i) (r i)) := by
  have width : Poly b (fun i=>NativeProbePackedBits.width (t i^8) (d i)) := by
    simp only [NativeProbePackedBits.width, NativeProbeLiteralProposal.wordSize,
      NativeProbeBinaryScalar.width, Nat.clog_pow _ _ (by decide : 1<2)]
    exact (ht.pow 8).max hd.clog
  exact ((ht.pow 8).sub (fun _=>1)).add
    (((hd.mul (hr.mul hd)).mul (hr.mul width)).add (hr.mul width))

theorem packet {N : ι→ℕ} (hA : Poly b A) (hb : Poly b (fun i=>(N i).size))
    (hd : Poly b d) (ht : Poly b t) :
    Poly b (fun i=>BitProbePaidCursor.packet (A i) (N i) (d i) (t i)) := by
  have h := ht.bitCap hd (hb.pow 2)
  exact ((const 128).mul (h.add (const 1))).mul
    (((((hA.add h.size).add hd).add (ht.pow 8)).add (const 2)).pow 2)

end BitYProbe.Poly
set_option linter.hashCommand false in
#print axioms BitYProbe.Poly.packet
set_option linter.hashCommand false in
#print axioms BitYProbe.Poly.trial
