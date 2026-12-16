module

public import BitScreenArithmeticCursor
public import ReachedNativeFiveScreens
public import SmallFactorStreamedWalk
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Astra 6.2. Run the actual combined screen through a single sequential
cursor, preserving the prefix outcome and the exact suffix for every node. -/
namespace BitScreenArithmeticGate
open FairStoppedSuffix FairStoppedSuffix.Reader SmallFactorStreamedTrials
open SmallFactorDispatcher MainPrivateScreenScan MainPrivateScreenReports
open LatePrivateReports (neutral stamp)
set_option maxHeartbeats 550000
set_option maxRecDepth 3800

def walkInput (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (B y L : ℕ) : (h a : ℕ)→0<a→Input (SmallPart.Tree a)
  | 0,a,pos => ret (leaf a pos)
  | h+1,a,pos => thenRead
      (BitScreenArithmeticCursor.nodeInput rh grh test B y L a pos)
      (SmallFactorStreamedWalk.afterInput (walkInput rh grh test B y L h))

theorem walk_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (B y L h a : ℕ) (pos : 0<a) :
    (ReachedFastGateDraft.walk rh grh test B y L h a pos).read=walkInput rh grh test B y L h a pos := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    rw [ReachedFastGateDraft.walk,walkInput,read_bind,BitScreenArithmeticCursor.node_agrees]
    apply congrArg (thenRead _)
    funext v
    cases v with
    | one eq => rfl
    | prime hp => rfl
    | exhausted big => rfl
    | divide d => simp only [SmallFactorFairTree.after,SmallFactorStreamedWalk.afterInput,read_bind,read_map,ih]
    | compress q => simp only [SmallFactorFairTree.after,SmallFactorStreamedWalk.afterInput,read_map,ih]

noncomputable def combinedInput (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (cap B base y L a : ℕ) (pos : 0<a) : Input (SmallPart.Tree a) :=
  thenRead (SmallFactorStreamedWalk.execute rh grh base L cap a pos) fun u =>
    let r := (SmallPart.extract base u).2
    let rp := FastEllipticMergedReport.residualPositive base u
    transform (walkInput rh grh test B y L cap r rp) (FastEllipticMergedReport.mergeTree base u)

theorem combined_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (cap B base y L a : ℕ) (pos : 0<a) :
    (ReachedFastGateDraft.combinedReader rh grh test cap B base y L a pos).read=
      combinedInput rh grh test cap B base y L a pos := by
  rw [ReachedFastGateDraft.combinedReader,combinedInput,read_bind,SmallFactorStreamedWalk.agrees]
  apply congrArg (thenRead _)
  funext u
  dsimp only
  rw [read_bind,walk_agrees]; rfl

noncomputable def gateInput (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ)
    (j : Fin 5) (a : ℕ) (pos : 0<a) : Input (Report N j a) :=
  if a≤N then
    transform (combinedInput rh grh NativeLiteralPrimeTest.test N N.size
      (LatePrivateCutoffs.baseCutoff k N j) (cutoff N j) N.size a pos) (stamp N j pos)
  else ret (stamp N j pos (neutral a pos))

theorem gate_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ)
    (j : Fin 5) (a : ℕ) (pos : 0<a) :
    (ReachedNativeFiveScreens.gate rh grh k N j a pos).read=gateInput rh grh k N j a pos := by
  by_cases fit : a≤N
  · simp only [ReachedNativeFiveScreens.gate,gateInput,if_pos fit,read_bind,combined_agrees]; rfl
  · simp only [ReachedNativeFiveScreens.gate,gateInput,if_neg fit]; rfl

end BitScreenArithmeticGate

set_option linter.hashCommand false in
#print axioms BitScreenArithmeticGate.walk_agrees
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticGate.combined_agrees
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticGate.gate_agrees
