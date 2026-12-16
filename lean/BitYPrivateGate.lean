module

public import BitYPrivateTreeRun
public import BitPrivatePaidScreen

@[expose] public section

/-! The installed five-screen gate can use the full counted genus tree
as its genus argument. The native suffix continuation is retained. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open MainPrivateScreenReports (Report)
open SmallFactorStreamedTrials (Input)
open BitScreenArithmeticCutoffs (baseCutoff)

set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

abbrev TreeRead (a : ℕ) := RO (RP (RT a) (RL RB))

theorem tree_tape_rel {n : ℕ} (r : Option (SmallPart.Tree n × List Bool)) : TreeRead n r (treeTape r) := by
  cases r with
  | none => rfl
  | some r =>
    obtain ⟨t,w⟩ := r
    exact ⟨_,rfl,_,_,rfl,rfl,bool_bits w⟩

def genusInputCode (Y L H A W : T) : T := .mk (.mk Y L) (.mk H (.mk A W))

noncomputable def genusApply (Y L H A W : T) : T :=
  .app (.literal (.pair runGenus .nil)) (genusInputCode Y L H A W)

theorem genus_apply (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {y L h a : ℕ} (pos : 0<a) {w : List Bool} {Y Lc H A W ρ : T}
    (hy : Eval Y ρ (num y)) (hl : Eval Lc ρ (num L)) (hh : Eval H ρ (num h))
    (ha : Eval A ρ (num a)) (hw : Eval W ρ (.bits w)) :
    Realizes (TreeRead a) (BitScreenArithmeticGenusPrefix.run rh grh BitCantorBudgetedTrial.execute y L h a pos w)
      (genusApply Y Lc H A W) ρ := by
  obtain ⟨_,_,run⟩ := genus_counted rh grh
  exact ⟨_,.app .literal (.mk (.mk hy hl) (.mk hh (.mk ha hw))) (run y L h a pos w _).value,
    tree_tape_rel _⟩

noncomputable def gateGenusBody (cutoff : T) : T :=
  let base := T.app (.app (.app cutoff (index 6)) (index 5)) (index 4)
  genusApply base (.app sizeCode (index 5)) (index 5) (index 3) (index 0)

noncomputable def paidGateBody (cutoff run : T) : T :=
  let native := T.app (T.app run (.literal .nil)) (.literal .nil)
  let args := T.app (T.app (T.app (T.app native (index 5)) (index 4)) (index 3)) (index 2)
  .app (.app (.app args (.literal .nil)) (.lam (gateGenusBody cutoff))) (index 0)

def lamN : ℕ → T → T
  | 0,p => p
  | n+1,p => .lam (lamN n p)

def frameN (p : T) : List T → T → T
  | [],ρ => ρ
  | x::xs,ρ => frameN p xs (.pair x (.pair (lamN xs.length p) ρ))

noncomputable def paidGateCode (cutoff run : T) : T := lamN 8 (paidGateBody cutoff run)

abbrev RReport {N : ℕ} {j : Fin 5} {a : ℕ} : Rel (Report N j a) := fun r =>
  more (RT a r.base) (more (RT ((SmallPart.extract (MainPrivateScreenReports.baseCutoff N j) r.base).2) r.fast)
    (fun _ => True))

abbrev GateOutput (N : ℕ) (j : Fin 5) (a : ℕ) := RO (RP (RReport (N := N) (j := j) (a := a)) (RL RB))

abbrev NativeGateRel : Rel (∀ (_ : RiemannHypothesis) (_ : CharacterAbel.GRH) (k N : ℕ)
    (i : Fin 5) (a : ℕ), 0<a → Input (SmallPart.Tree a) → Input (Report N i a)) :=
  Arrow (BitXCode.Erased RiemannHypothesis) fun _ =>
    Arrow (BitXCode.Erased CharacterAbel.GRH) fun _ =>
      Arrow RN fun _ => Arrow RN fun N => Arrow (RF 5) fun i => Arrow RN fun a =>
        Arrow (BitXCode.Erased (0<a)) fun _ => Arrow (Arrow (RL RB) (fun _ => TreeRead a)) fun _ =>
          Arrow (RL RB) fun _ => GateOutput N i a

abbrev CutoffRel : Rel (ℕ → ℕ → Fin 5 → ℕ) := Arrow RN fun _ => Arrow RN fun _ => Arrow (RF 5) fun _ => RN

abbrev PaidGateRel : Rel (∀ (_ : RiemannHypothesis) (_ : CharacterAbel.GRH) (k N : ℕ)
    (i : Fin 5) (a : ℕ), 0<a → Input (Report N i a)) :=
  Arrow (BitXCode.Erased RiemannHypothesis) fun _ =>
    Arrow (BitXCode.Erased CharacterAbel.GRH) fun _ =>
      Arrow RN fun _ => Arrow RN fun N => Arrow (RF 5) fun i => Arrow RN fun a =>
        Arrow (BitXCode.Erased (0<a)) fun _ => Arrow (RL RB) fun _ => GateOutput N i a

theorem paid_gate_genus (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) {a : ℕ} (pos : 0<a) (w : List Bool) :
    (BitPrivatePaidScreen.paidWalk rh grh k N i a pos w).out =
      BitScreenArithmeticGenusPrefix.run rh grh BitCantorBudgetedTrial.execute (baseCutoff k N i) N.size N a pos w := by
  let y := baseCutoff k N i
  calc
    _ = SmallFactorStreamedWalk.execute rh grh y N.size N a pos w :=
      BitCantorPaidTreeBound.guarded_eq rh grh y N.size N a N pos _ w le_rfl
    _ = _ := congrFun (BitScreenArithmeticGenusPrefix.run_agrees rh grh _
      (BitCantorBudgetedTrial.exact_trial rh grh) y N.size N a pos).symm w

noncomputable def gateEnv (cutoff run : T) (k N : ℕ) (i : Fin 5) (a : ℕ) (w : List Bool) (ρ : T) : T :=
  frameN (paidGateBody cutoff run) [.nil,.nil,num k,num N,num i.val,num a,.nil,.bits w] ρ

end BitYPrivate
