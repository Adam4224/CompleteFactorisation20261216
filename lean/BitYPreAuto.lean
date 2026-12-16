module

public import BitYCost
public import Lean
public meta import Lean

public section

/-! Compose `Within` receipts through emitted tree syntax. Supplied receipts
can cover arbitrary subexpressions. Boolean and tag branches are followed
only when the supplied receipts determine the reached arm. -/
namespace BitYPre

open BitXCode BitYCost

theorem chooseLow {p a ρ y : T} {i j : ℕ} (b : T)
    (h : Within p ρ .nil i) (u : Within a ρ y j) :
    Within (.branch p a b) ρ y (i+j+1) := Within.no h u

theorem chooseHigh {p b ρ v w y : T} {i j : ℕ} (a : T)
    (h : Within p ρ (.pair v w) i) (u : Within b ρ y j) :
    Within (.branch p a b) ρ y (i+j+1) := Within.yes h u

meta section
open Lean Meta Elab Term

initialize registerTraceClass `BitYPre.receipt

private def pairExpr (a b : Expr) : Expr := mkApp2 (.const ``T.pair []) a b

private def asPair (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let v ← whnf e
  if v.isAppOfArity ``T.pair 2 then
    let a := v.getAppArgs
    return some (a[0]!,a[1]!)
  return none

private def needPair (e : Expr) : MetaM (Expr × Expr) := do
  let some children ← asPair e | throwError "expected a binary tree pair in {e}"
  return children

private def isNil (e : Expr) : MetaM Bool := return (← whnf e).isConstOf ``T.nil

private def tagVal (e : Expr) : Nat → MetaM Nat
  | 0 => throwError "tree instruction tag exceeds seven"
  | k+1 => do
    if ← isNil e then return 0
    let (l,r) ← needPair e
    unless ← isNil l do throwError "malformed instruction tag {e}"
    return (← tagVal r k)+1

private partial def simplifyProjection (v : Expr) : MetaM Expr := do
  let v := v.headBeta
  let right := v.isAppOfArity ``T.right 1
  if v.isAppOfArity ``T.left 1 || right then
    let t ← whnf v.appArg!
    if t.isAppOfArity ``T.pair 2 then
      let children := t.getAppArgs
      simplifyProjection (if right then children[1]! else children[0]!)
    else if t.isConstOf ``T.nil then pure t else pure v
  else pure v

private def receiptValue (receipt : Expr) : MetaM Expr := do
  let typ ← inferType receipt
  simplifyProjection typ.getAppArgs[2]!

private def supplied (rules : Array (Expr × Expr)) (recur : Expr → Expr → MetaM Expr)
    (p ρ : Expr) : MetaM (Option Expr) := do
  for (proof,typ) in rules do
    if let .some e ← observing? (do
      let (xs,_,result) ← forallMetaTelescope typ
      unless result.isAppOfArity ``Within 4 do
        throwError "expected a Within receipt, saw {result}"
      let args := result.getAppArgs
      unless ← isDefEq args[0]! p do throwError "different expression"
      unless ← isDefEq args[1]! ρ do throwError "different environment"
      trace[BitYPre.receipt] "trying candidate {proof}"
      for x in xs do
        if let .mvar id ← instantiateMVars x then
          let request ← instantiateMVars (← id.getType)
          if request.isAppOfArity ``Within 4 then
            let keys := request.getAppArgs
            let justification ← recur keys[0]! keys[1]!
            let value ← receiptValue justification
            unless ← isDefEq value keys[2]! do
              trace[BitYPre.receipt] "value mismatch in candidate {proof}, got {value} instead of {keys[2]!}"
              throwError "receipt result does not match"
            let actual := (← inferType justification).getAppArgs
            unless ← isDefEq actual[3]! keys[3]! do throwError "receipt price does not match"
            id.assign justification
          else if ← isProp request then
            try id.assumption catch _ => pure ()
      let candidate ← instantiateMVars (mkAppN proof xs)
      if candidate.hasExprMVar then
        trace[BitYPre.receipt] "unresolved parameters in {candidate}"
        throwError "unresolved receipt parameters"
      trace[BitYPre.receipt] "used candidate {proof}"
      pure candidate) then
      return some e
  return none

private def derive (rules : Array (Expr × Expr)) : Nat → Expr → Expr → MetaM Expr
  | 0,p,_ => throwError "visit derivation exceeded nesting depth at {p}"
  | n+1,p,ρ => do
    if let some proof ← supplied rules (derive rules n) p ρ then return proof
    let (tag,args) ← needPair p
    let next := fun e => derive rules n e ρ
    match ← tagVal tag 8 with
    | 0 => mkAppOptM ``Within.literal #[some args, some ρ]
    | 1 => mkAppOptM ``Within.env #[some ρ]
    | 2 => mkAppM ``Within.fst #[← next args]
    | 3 => mkAppM ``Within.snd #[← next args]
    | 4 =>
      let (a,b) ← needPair args
      mkAppM ``Within.mk #[← next a,← next b]
    | 5 =>
      let (t,other) ← needPair args
      let (a,b) ← needPair other
      let cond ← next t
      let z ← receiptValue cond
      if ← isNil z then
        mkAppM ``chooseLow #[b,cond,← next a]
      else if (← asPair z).isSome then
        mkAppM ``chooseHigh #[a,cond,← next b]
      else
        throwError "unresolved branch value at {t}; supply a receipt for the branch test"
    | 6 => mkAppOptM ``Within.lam #[some args,some ρ]
    | 7 =>
      let (f,a) ← needPair args
      let first ← next f
      let arg ← next a
      let closure ← receiptValue first
      let (code,_) ← needPair closure
      let input ← receiptValue arg
      let body ← derive rules n code (pairExpr input closure)
      mkAppM ``Within.app #[first,arg,body]
    | _ => throwError "unknown instruction in {p}"

syntax (name := withinEval) "within_eval% " term " at " term " using " "[" term,* "]" : term

@[term_elab withinEval] def elabWithin : TermElab := fun stx expectedType => do
  let `(within_eval% $p at $env using [$rs,*]) := stx | throwUnsupportedSyntax
  let ty := some (.const ``T [])
  let code ← elabTermEnsuringType p ty
  let ρ ← elabTermEnsuringType env ty
  let rules ← rs.getElems.mapM fun r => do
    let h ← elabTerm r none
    return (h, ← inferType h)
  let proof ← derive rules 180 code ρ
  let proof ← instantiateMVars proof
  match expectedType with
  | none => pure proof
  | some typ => Lean.Elab.Term.ensureHasType (some typ) proof

end

example (r : T) : Within (.literal r) .nil r 1 := within_eval% (T.literal r) at T.nil using []

example (x y ρ : T) : Within (.app (.app (.lam (.lam (.mk (.fst .outer) .arg))) (.literal x)) (.literal y))
    ρ (.pair x y) 14 := by
  have h := within_eval% (T.app (.app (.lam (.lam (.mk (.fst .outer) .arg))) (.literal x)) (.literal y)) at ρ using []
  exact h.mono (by decide)

example {A B x a ρ : T} {i j : ℕ} (t : Within A ρ .nil i) (v : Within B ρ x j) :
    Within (.branch A B a) ρ x (i+j+1) := within_eval% (T.branch A B a) at ρ using [t,v]

end BitYPre
