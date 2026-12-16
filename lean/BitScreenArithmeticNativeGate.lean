module

public import Batteries.Tactic.OpenPrivate
public import BitScreenArithmeticGate
public import BitScreenArithmeticCutoffs
public import BitScreenArithmeticGenusPrefix

@[expose] public section

/-! Astra 6.2. The concrete sequential gate with its supplied genus prefix
and numerical cutoffs. No fast reader tree is used. -/
namespace BitScreenArithmeticNativeGate
open SmallFactorStreamedTrials
open MainPrivateScreenScan MainPrivateScreenReports
open LatePrivateReports (neutral stamp)
set_option maxHeartbeats 320000
set_option maxRecDepth 2400

def withGenus {a : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (cap B base target L : ℕ)
    (genus : Input (SmallPart.Tree a)) : Input (SmallPart.Tree a) :=
  thenRead genus fun u =>
    let r := (SmallPart.extract base u).2
    let rp := FastEllipticMergedReport.residualPositive base u
    transform (BitScreenArithmeticGate.walkInput rh grh test B target L cap r rp)
      (FastEllipticMergedReport.mergeTree base u)

def prepared (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ)
    (j : Fin 5) (a : ℕ) (pos : 0<a) (base target : ℕ)
    (genus : Input (SmallPart.Tree a)) : Input (Report N j a) :=
  if a≤N then transform (withGenus rh grh NativeLiteralPrimeTest.test N N.size base target N.size genus)
    (stamp N j pos)
  else ret (stamp N j pos (neutral a pos))

theorem prepared_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ)
    (j : Fin 5) (a : ℕ) (pos : 0<a) (base target : ℕ) (genus : Input (SmallPart.Tree a))
    (hb : base=LatePrivateCutoffs.baseCutoff k N j)
    (ht : target=cutoff N j)
    (hg : genus=SmallFactorStreamedWalk.execute rh grh base N.size N a pos) :
    prepared rh grh N j a pos base target genus=(ReachedNativeFiveScreens.gate rh grh k N j a pos).read := by
  subst base
  subst target
  subst genus
  rw [BitScreenArithmeticGate.gate_agrees]; rfl

def run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ)
    (j : Fin 5) (a : ℕ) (pos : 0<a) (genus : Input (SmallPart.Tree a)) :
    Input (Report N j a) :=
  prepared rh grh N j a pos (BitScreenArithmeticCutoffs.baseCutoff k N j)
    (BitScreenArithmeticCutoffs.target N j) genus

theorem run_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ)
    (npos : 0<N) (j : Fin 5) (a : ℕ) (pos : 0<a) (genus : Input (SmallPart.Tree a))
    (hg : genus=SmallFactorStreamedWalk.execute rh grh (LatePrivateCutoffs.baseCutoff k N j)
      N.size N a pos) :
    run rh grh k N j a pos genus=(ReachedNativeFiveScreens.gate rh grh k N j a pos).read := by
  apply prepared_agrees rh grh k N j a pos _ _ genus
    (BitScreenArithmeticCutoffs.base_cutoff_eq k npos j) (BitScreenArithmeticCutoffs.target_eq npos j)
  simpa only [BitScreenArithmeticCutoffs.base_cutoff_eq k npos j] using hg

def runWithTrial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ)
    (j : Fin 5) (a : ℕ) (pos : 0<a) (tn : BitScreenArithmeticGenusPrefix.Trial) :
    Input (Report N j a) :=
  if a≤N then
    run rh grh k N j a pos (BitScreenArithmeticGenusPrefix.run rh grh tn
      (BitScreenArithmeticCutoffs.baseCutoff k N j) N.size N a pos)
  else ret (stamp N j pos (neutral a pos))

theorem run_with_trial_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ)
    (npos : 0<N) (j : Fin 5) (a : ℕ) (pos : 0<a) (tn : BitScreenArithmeticGenusPrefix.Trial)
    (law : BitScreenArithmeticGenusPrefix.ExactTrial tn) :
    runWithTrial rh grh k N j a pos tn=(ReachedNativeFiveScreens.gate rh grh k N j a pos).read := by
  by_cases fit : a≤N
  · rw [runWithTrial,if_pos fit]
    apply run_agrees rh grh k N npos j a pos
    rw [BitScreenArithmeticGenusPrefix.run_agrees rh grh tn law,
      BitScreenArithmeticCutoffs.base_cutoff_eq k npos j]
  · simp only [runWithTrial,ReachedNativeFiveScreens.gate,if_neg fit]; rfl

end BitScreenArithmeticNativeGate

set_option linter.hashCommand false in
#print axioms BitScreenArithmeticNativeGate.prepared_agrees
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticNativeGate.run_agrees
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticNativeGate.run_with_trial_agrees
