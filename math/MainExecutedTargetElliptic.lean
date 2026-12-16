module

public import MainExecutedAlgebraicGate
public import Mathlib.Data.Nat.Size
public import FastEllipticTargetTree
import all MainExecutedAlgebraicGate

@[expose] public section

/-! Astra 6.2. The actual executed main algebraic report keeps the same
tapes and numerical prices with only Lenstra's central order estimate. -/
noncomputable section
namespace MainExecutedTargetElliptic
open MainExecutedAlgebraicGate FastEllipticTargetOnly
open Filter Finset Real FifthWindowCase
open FifthPrintedGateWiring (TreeResult incompleteTrees)
open CantorPointCountFibres
open private takeLeft takeRight projected priceInstance from MainExecutedAlgebraicGate
open scoped Classical Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000
theorem gate (rh : RiemannHypothesis) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (elliptic : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(i : ℕ)(high : Bool)(a : ℕ),baseBits N≤ i → i≤firstBits N → 0<a → a≤N^3 →
    (∀p : ℕ,p.Prime → 2^baseBits N<p → p∣a → p≤2^i → ¬NumericalPrimeBands.bad p) →
    16*(incompleteTrees N (2^i) (report N i high a)).card≤Fintype.card (Coins N) := by
  obtain ⟨bmin,ymin,fast⟩ := FastEllipticTargetTree.gateSixteenth rh (publishedFibres lpp) cp elliptic
  obtain ⟨umin,slow⟩ := eventually_atTop.mp (MainExecutedRationalGate.allReports rh (publishedFibres lpp))
  filter_upwards [MainInternalRational.baseTop.eventually_ge_atTop (max bmin (max ymin umin)),
    eventually_gt_atTop (0:ℕ)] with N cut pos
  intro i hi a lower upper apos fit good
  have base : bmin≤2^baseBits N := (le_max_left _ _).trans cut
  have raised := Nat.pow_le_pow_right (by decide : 0<2) lower
  have cy : ymin≤2^i := ((le_max_left _ _).trans ((le_max_right _ _).trans cut)).trans raised
  have cu : umin≤2^i := ((le_max_right _ _).trans ((le_max_right _ _).trans cut)).trans raised
  have loc : 16*(incompleteTrees N (2^i) (localReport N i hi a)).card≤Fintype.card (Pair N i) := by
    cases hi with
    | false =>
      let f := MainExecutedRationalGate.report N (2^i) a
      have b := slow (2^i) cu N a pos apos fit
      exact takeLeft (B:=High N i) f b
    | true =>
      let pp := fun v : ℕ=>decide v.Prime
      let f := FastEllipticTreeGate.report pp (N^3) N.size (2^baseBits N) (2^i) N.size a apos fit
      have b := fast N (N^3) N.size (2^baseBits N) (2^i) a apos fit base cy raised
        (Nat.size_pos.mpr pos) (bitFit fit) good pp (fun _=>rfl)
      have eq : localReport N i true a=(fun t : Pair N i=>f t.2) := by
        funext t
        simp only [localReport,if_true,dif_pos (And.intro apos fit),f,pp]
      rw [eq]
      exact takeRight (A:=Low N i) f b
  let idx : Index N := ⟨i,Nat.lt_succ_of_le upper⟩
  have h := projected (A:=fun j : Index N=>Pair N j.val) idx (localReport N i hi a) loc
  have eq : report N i hi a=(fun t : Coins N=>localReport N i hi a (t idx)) := by
    funext t
    simp only [report,dif_pos upper,idx]
  rw [eq]
  exact priceInstance _ _ _ h

end MainExecutedTargetElliptic
#print axioms MainExecutedTargetElliptic.gate
