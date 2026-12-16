module

public import MainExecutedAlgebraicGate
public import LateInternalGeometry
public import FastEllipticTargetTree
import all MainExecutedAlgebraicGate

@[expose] public section

/-! Astra 6.2. The executed main algebraic report has the actual late
terminal stripping cutoff, and reads only its reached stage and level. -/
noncomputable section
namespace LateInternalExecutedAlgebraic

open Filter Finset Real
open LateInternalGeometry
open FifthPrintedGateWiring (TreeResult incompleteTrees)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open private takeLeft takeRight projected priceInstance from MainExecutedAlgebraicGate
open scoped Classical Topology
set_option maxRecDepth 16500
set_option maxHeartbeats 4500000

abbrev Low (N i : ℕ) := MainExecutedRationalGate.Tape N (2^i)
abbrev High (k N i : ℕ) := FastEllipticTreeGate.GateTape (N^3) N.size (2^lower k N) (2^i) N.size
abbrev Pair (k N i : ℕ) := Low N i × High k N i
abbrev Index (k N : ℕ) := Fin (upper k N+1)
abbrev Coins (k N : ℕ) := (j : Index k N)→Pair k N j.val

def localReport (k N i : ℕ) (high : Bool) (a : ℕ) (t : Pair k N i) : TreeResult a :=
  if high then
    if h : 0<a ∧ a≤N^3 then
      FastEllipticTreeGate.report (fun v=>decide v.Prime) (N^3) N.size (2^lower k N) (2^i) N.size a h.1 h.2 t.2
    else ⟨none,none⟩
  else MainExecutedRationalGate.report N (2^i) a t.1

def report (k N i : ℕ) (high : Bool) (a : ℕ) (t : Coins k N) : TreeResult a :=
  if h : i≤upper k N then localReport k N i high a (t ⟨i,Nat.lt_succ_of_le h⟩) else ⟨none,none⟩

theorem gate {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (elliptic : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(i : ℕ)(high : Bool)(a : ℕ),lower k N≤ i → i≤upper k N → 0<a → a≤N^3 →
    (∀p : ℕ,p.Prime → 2^lower k N<p → p∣a → p≤2^i → ¬NumericalPrimeBands.bad p) →
    16*(incompleteTrees N (2^i) (report k N i high a)).card≤Fintype.card (Coins k N) := by
  obtain ⟨bmin,ymin,fast⟩ := FastEllipticTargetTree.gateSixteenth rh (publishedFibres lpp) cp elliptic
  obtain ⟨umin,slow⟩ := eventually_atTop.mp (MainExecutedRationalGate.allReports rh (publishedFibres lpp))
  filter_upwards [MainInternalRational.baseTop.eventually_ge_atTop (max bmin (max ymin umin)),
    eventually_gt_atTop (0:ℕ)] with N fixed pos
  intro i hi a lo up apos fit good
  have desc : FifthWindowCase.baseBits N≤lower k N := NativeLateMainIncoming.baseMonotone late N
  have geom : max bmin (max ymin umin)≤2^lower k N :=
    fixed.trans (Nat.pow_le_pow_right (by decide) desc)
  have base : bmin≤2^lower k N := (le_max_left _ _).trans geom
  have raised : (2:ℕ)^lower k N≤2^i := Nat.pow_le_pow_right (by decide) lo
  have cy : ymin≤2^i := ((le_max_left _ _).trans ((le_max_right _ _).trans geom)).trans raised
  have cu : umin≤2^i := ((le_max_right _ _).trans ((le_max_right _ _).trans geom)).trans raised
  have loc : 16*(incompleteTrees N (2^i) (localReport k N i hi a)).card≤Fintype.card (Pair k N i) := by
    cases hi with
    | false =>
      exact takeLeft (B:=High k N i) (MainExecutedRationalGate.report N (2^i) a) (slow (2^i) cu N a pos apos fit)
    | true =>
      let pp := fun v : ℕ=>decide v.Prime
      let f := FastEllipticTreeGate.report pp (N^3) N.size (2^lower k N) (2^i) N.size a apos fit
      have b := fast N (N^3) N.size (2^lower k N) (2^i) a apos fit base cy raised
        (Nat.size_pos.mpr pos) (MainExecutedAlgebraicGate.bitFit fit) good pp (fun _=>rfl)
      have eq : localReport k N i true a=(fun t : Pair k N i=>f t.2) := by
        funext t
        simp only [localReport,if_true,dif_pos (And.intro apos fit),f,pp]
      rw [eq]
      exact takeRight (A:=Low N i) f b
  let idx : Index k N := ⟨i,Nat.lt_succ_of_le up⟩
  have p := projected (A:=fun j : Index k N=>Pair k N j.val) idx (localReport k N i hi a) loc
  have eq : report k N i hi a=(fun t : Coins k N=>localReport k N i hi a (t idx)) := by
    funext t
    simp only [report,dif_pos up,idx]
  rw [eq]
  exact priceInstance _ _ _ p

end LateInternalExecutedAlgebraic
set_option linter.hashCommand false in
#print axioms LateInternalExecutedAlgebraic.gate
