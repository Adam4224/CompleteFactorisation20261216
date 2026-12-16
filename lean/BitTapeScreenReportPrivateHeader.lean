module

public import BitTapeScreenReportHeader
public import BitYPrivateCutoffs
public import BitXCodeSmallTree

@[expose] public section

/-! The exact private screen callback, on reached positive arguments. -/
noncomputable section
namespace BitTape.ScreenReport
open BitXCode (T num smallTree)
open TreeIO (state)
open MainPrivateScreenReports (Report)
open LateInternalGatePrices (genus elliptic)
open BitScreenArithmeticCutoffs (baseCutoff target)

def privateInput (k N : ℕ) (i : Fin 5) (a : ℕ) :=
  T.pair (num k) (.pair (num N) (.pair (num i.val) (num a)))

def privateOutput {N : ℕ} {i : Fin 5} {a : ℕ} (r : Report N i a) :=
  T.pair (smallTree r.base) (.pair (smallTree r.fast) .nil)

def privateCost (d k N : ℕ) (i : Fin 5) :=
  (k+N.size+2)^d * (genus (baseCutoff k N i)+elliptic (target N i)+1)

def PrivateSpec (P : Draw.Block Pair.Port) (d : ℕ) : Prop :=
  ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) (i : Fin 5)
    (a : ℕ) (pos : 0<a) (_ : a≤N) {w t : List Bool} {r : Report N i a},
    BitPrivatePaidScreen.gate rh grh k N i a pos w=some (r,t) →
    ∃ u, w=u++t ∧ P.Exec (state (privateInput k N i a) true) (state (privateOutput r) false)
      u (privateCost d k N i)

end BitTape.ScreenReport
