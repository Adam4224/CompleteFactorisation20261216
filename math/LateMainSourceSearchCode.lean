module

public import LateMainSourceVerification
public import LateMainSourceWordSupport
public import LateMainSourceChildAddress
public import AuxiliaryExecutedGatePrice
public import FastEllipticTargetTree
import all MainRoutedRaw

@[expose] public section

/-! Astra 6.2. A real capped late main source transaction. The raw
rank, reports, certified arguments and immediate child marks all
come from the same original field word. -/
noncomputable section
namespace LateMainSourceSearch
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open FifthIncomingPublic (BaseFamily marked)
open MainPrivateGenusLimit (Rough)
open MainRoutedSchedule (Tagged)
open MainRoutedRational (lowEdge)
open NativeLateMainSchedule (childCeiling baseBits levelBits)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (ordinary)
open FieldIncidences (Point)
open FifthPrintedGateWiring (TreeResult Report accepts misses incompleteTrees missesFromTrees rationalArgument algebraicArgument)
open MainRoutedSchedule (Bands)
open LateMainSourceFirstStep (Child children)
open LateSourceCommonQuota (domain)
open LateMainSourceCleanPoint (Bad clean fails)
open LateMainSourceNorm (Supported)
open FifthSourceIncidence (pointSlope)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word)
open FifthPrintedStoppedSource (algebraicInverse rawInverse)
open MainInternalDepthFirst (budgetScale)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open scoped Topology Classical BigOperators
open private pointsSubset from MainRoutedRaw
set_option maxHeartbeats 22000000
set_option maxRecDepth 25000

abbrev RatCoins (N : ℕ) := MainExecutedRationalGate.Tape N (y N)
abbrev AlgCoins (k N : ℕ) (i : Fin 5) :=
  FastEllipticTreeGate.GateTape (N^3) N.size (LatePrivateCutoffs.base k N) (childCeiling k N i) N.size

def algReport (k N : ℕ) (i : Fin 5) (a : ℕ) (bits : AlgCoins k N i) : TreeResult a :=
  if f : 0<a ∧ a≤N^3 then
    FastEllipticTreeGate.report (fun p=>decide p.Prime) (N^3) N.size (LatePrivateCutoffs.base k N)
      (childCeiling k N i) N.size a f.1 f.2 bits
  else ⟨none,none⟩

def code (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (fieldBad : ℤ) {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word) :
    RoutedSourceTransaction.Code N p (y N) (childCeiling k N i) (domain k N i p Q r)
      (rationalArgument p Q r) (algebraicArgument n Q r f xs) Unit (RatCoins N) (AlgCoins k N i) (Tape C (N.size+1)) where
  rational _ v bits := (MainExecutedRationalGate.report N (y N) (rationalArgument p Q r v) bits).report (y N)
  algebraic _ v _ bits := (algReport k N i (algebraicArgument n Q r f xs v) bits).report (childCeiling k N i)
  resume _ _ := ()
  cont _ v _ _ a bits :=
    MainInternalChildLoop.run (fun _ q coin=>((),descend q (pointSlope q v) coin)) (N.size+1)
      (ordered (LatePrivateCutoffs.base k N) fieldBad a.factors) bits ()

/-- Delay reduction of the rational ceiling in the dependent search tape. -/
def rawTapeInverse (k : ℕ) : ℕ → ℕ
  | 0 => rawInverse (LatePrivateCutoffs.zetaQ k) 0
  | n+1 => rawInverse (LatePrivateCutoffs.zetaQ k) (n+1)

theorem rawTapeInverse_eq (k N : ℕ) :
    rawTapeInverse k N = rawInverse (LatePrivateCutoffs.zetaQ k) N := by
  cases N <;> rfl

abbrev Address (k N : ℕ) (i : Fin 5) (p Q r : ℕ) (C : Type) :=
  RoutedSourceTransaction.SearchTape N (domain k N i p Q r) (RatCoins N) (AlgCoins k N i)
    (Tape C (N.size+1)) (rawTapeInverse k N)

def run (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (fieldBad : ℤ) {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word) (bits : Address k N i p Q r C) :
    Outcome N Word :=
  let z:=LatePrivateCutoffs.zetaQ k
  (RoutedSourceTransaction.run (code k N i n p Q r f xs fieldBad descend)
    (algebraicInverse z N) (rawTapeInverse k N) bits ()).2

theorem baseBelow (k N : ℕ) (i : Fin 5) : LatePrivateCutoffs.base k N≤childCeiling k N i := by
  rw [LatePrivateCutoffs.base_eq,←NativeLateMainSchedule.terminal]
  exact Nat.pow_le_pow_right (by decide) (le_max_left _ _)

theorem baseTop {k : ℕ} (late : 15≤k) : Tendsto (LatePrivateCutoffs.base k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [MainInternalRational.baseTop.eventually_ge_atTop a] with N old
  rw [LatePrivateCutoffs.base_eq,←NativeLateMainSchedule.terminal]
  exact old.trans (Nat.pow_le_pow_right (by decide) (NativeLateMainIncoming.baseMonotone late N))

theorem algebraicPrice {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (a : ℕ),0<a → a≤N^3 →
    (∀q : ℕ,q.Prime → LatePrivateCutoffs.base k N<q → q∣a → q≤childCeiling k N i → ¬NumericalPrimeBands.bad q) →
    16*(incompleteTrees N (childCeiling k N i) (algReport k N i a)).card≤Fintype.card (AlgCoins k N i) := by
  obtain ⟨bMin,yMin,fast⟩:=FastEllipticTargetTree.gateSixteenth rh (publishedFibres lpp) cp models
  filter_upwards [(baseTop late).eventually_ge_atTop (max bMin yMin),eventually_gt_atTop (0:ℕ)]
    with N cut np
  intro i a ap fit good
  have b := (le_max_left bMin yMin).trans cut
  have y := ((le_max_right bMin yMin).trans cut).trans (baseBelow k N i)
  have eq : algReport k N i a=
      FastEllipticTreeGate.report (fun p=>decide p.Prime) (N^3) N.size (LatePrivateCutoffs.base k N)
        (childCeiling k N i) N.size a ap fit := by
    funext t
    simp only [algReport,dif_pos (And.intro ap fit)]
  rw [eq]
  exact fast N (N^3) N.size (LatePrivateCutoffs.base k N) (childCeiling k N i) a ap fit b y (baseBelow k N i)
    (Nat.size_pos.mpr np) (MainExecutedAlgebraicGate.bitFit fit) good (fun p=>decide p.Prime) (fun _=>rfl)

def NextPrice {k N : ℕ} {i : Fin 5} (tree : Bad (fun q : Child k N i=>q.val)) (Q r : ℕ)
    {n : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) {C : Type} [Fintype C] (descend : ∀q : ℕ,ZMod q→C→Outcome N Word) : Prop :=
  ∀(q : Child k N i) (t : ZMod q.val),marked Q r f t xs → ¬tree q Q r t xs →
    budgetScale N*((univ : Finset C).filter (fun z=>(descend q.val t z).failedFlag=true)).card≤Fintype.card C


end LateMainSourceSearch
