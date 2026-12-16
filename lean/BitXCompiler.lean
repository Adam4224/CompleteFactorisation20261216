module

public import BitXTables
public import BitXLet
public import BitXCodeZModRoots
public import BitXCodeListSearch
public import BitXCodeListEnd
public import BitXCodeBoundedDecisions
public import BitXCodeListOps
public import BitXCodeSeqOption
public import BitXCodeSeqFamily
public import BitXCodeListGet
public import BitXCodeListSort
public import BitXTransport
public import BitXCodeSmallTreeBrec
public import BitXCodeFinOps
public import BitXCodeJacobi
public import BitXCodeExprBrec
public import BitXCodeFin
public import BitXCodeFinsetImage
public import KalaiExactCoin
public import BitXFinCases
public import BitXCodeFix
public import BitXCodeZModOps
public import BitXCodeRec
public import BitXCodeZModArith
public import BitXSelect
public import BitXCodeRatOps
public import BitXCodeSmallTreeRec
public import BitXCodeNatAdvanced
public import BitXCodeFinsetFilter
public import BitXCodeFinsetFold
public import BitXStruct
public import BitXCodeFinsetRange
public import BitXCodeIntOps
public import BitXCodeNatSize
public import BitXCodeNatMul
public import BitXCodeNatDiv
public import BitXCodeNatOps
public import Lean
public meta import Lean

@[expose] public section

open Lean Meta Elab Tactic BitXCode
/-! Generate proofs as well as tree code. Each result must be accepted
by the kernel as an instance of Realizes, including its argument encoding. -/


namespace BitXCode

def RWord : ∀ n, Rel (KalaiExactCoin.Word n)
  | 0 => BitXCode.Erased Unit
  | n+1 => RP RB (RWord n)
end BitXCode

public meta section
namespace XCompile

def tree := mkConst ``T

def taggedType (n : Name) : Bool := [
  `BitProbeDenseTree.State,
  `PrivateChronological.Slot,
  `MainPrivateStoppedDriver.SlotReply,
  `PrivateChronologicalLinear.Outcome,
  `MainInternalChildLoop.Outcome,
  `SmallFactorDispatcher.Outcome,
  `SmallFactorPreparation.Step,
  `GuardedCantorArithmetic.Result,
  `GenusTwoCompositeDraw.Guard,
  `GuardedEllipticArithmetic.RawPoint,
  `BitCantorBudgetedTrial.State,
  `BitLazyPrivateClock.Pending,
  `MainPrivateScreenScan.ScanResult,
  `FifthSignedSourceWord.RationalKey,
  `BitMountColumns.Test,
  `AuxiliaryExecutedFrame.Mode,
  `PrintedPublicMatrixLayout.Key,
  `PublicDependencyLedger.Key,
  `MainPrivateScreenScan.Exhaustion,
  `MainPrivateStoppedDriver.Halt,
  `GuardedPublicDependency.Failure].contains n

def taggedPred (k : Nat) := mkApp (mkConst ``variantTag) (mkRawNatLit k)

def moreFields (parts : Array Expr) : Expr := Id.run do
  let mut out := mkLambda `_ .default tree (mkConst ``True)
  for p in parts.reverse do out := mkApp2 (mkConst ``more) p out
  return out

mutual
partial def relation (ty : Expr) : MetaM Expr := do
  let t := ty.cleanupAnnotations.headBeta
  if t.getAppFn.isLambda || t.getAppFn.isLet || t.getAppFn.isMData then
    let u ← whnfCore t
    if u != t then return ← relation u
  if ← isProp t then return ← mkAppM ``BitXCode.Erased #[t]
  if t.isConstOf ``PUnit then return ← mkAppM ``BitXCode.Erased #[t]
  if t.isAppOfArity ``PProd 2 then
    return ← mkAppM ``RPP #[← relation t.appFn!.appArg!,← relation t.appArg!]
  if t.isAppOfArity ``Nat.below 2 then
    return ← mkAppOptM ``RNBelow #[t.appFn!.appArg!,← famRel t.appFn!.appArg!,t.appArg!]
  if t.isAppOfArity ``List.below 3 then
    let a := t.getAppArgs
    return ← mkAppOptM ``RLBelow #[a[0]!,a[1]!,← famRel a[1]!,a[2]!]
  if t.isAppOfArity ``List.rec 5 || t.isAppOfArity ``Nat.rec 4 then
    let xs := t.getAppArgs
    let recFn := xs[xs.size-2]!
    let mot? ← lambdaTelescope recFn fun args body => do
      if body.isAppOfArity ``PProd 2 then
        let tgt := body.appFn!.appArg!
        let arg := args[args.size-2]!
        return some (← mkLambdaFVars #[arg] tgt)
      return none
    if let some m := mot? then
      if t.isAppOf ``List.rec then
        return ← mkAppOptM ``RLBelow #[xs[0]!,m,← famRel m,t.appArg!]
      else
        return ← mkAppOptM ``RNBelow #[m,← famRel m,t.appArg!]
  if t.isAppOfArity ``Multiset 1 then return ← mkAppM ``RMulti #[← relation t.appArg!]
  if t.isAppOfArity ``Finset 1 then return ← mkAppM ``RFinset #[← relation t.appArg!]
  if t.isAppOfArity ``Fintype 1 then return ← mkAppM ``RFintype #[← relation t.appArg!]
  if t.isAppOfArity ``Quot 2 then return ← mkAppM ``RQuot #[t.appArg!, ← relation t.appFn!.appArg!]
  if t.isAppOfArity ``SmallPart.Tree.rec 8 then
    let a := t.getAppArgs
    let m ← lambdaTelescope a[5]! fun xs body => do
      unless body.isAppOfArity ``PProd 2 && xs.size == 4 do throwError "Unexpected tree recursion type {body}"
      mkLambdaFVars #[xs[0]!,xs[1]!] body.appFn!.appArg!
    let r ← forallBoundedTelescope (← inferType m) (some 2) fun xs _ => do
      mkLambdaFVars xs (← relation (mkAppN m xs))
    return ← mkAppOptM ``RTBelow #[m,r,a[6]!,a[7]!]
  if t.isAppOfArity ``SmallPart.Tree.below 3 then
    let a := t.getAppArgs
    let r ← forallBoundedTelescope (← inferType a[0]!) (some 2) fun xs _ => do
      mkLambdaFVars xs (← relation (mkAppN a[0]! xs))
    return ← mkAppOptM ``RTBelow #[a[0]!,r,a[1]!,a[2]!]
  if t.isAppOfArity ``SmallPart.Tree 1 then return ← mkAppM ``RT #[t.appArg!]
  if t.isConstOf ``Rat then return mkConst ``RQ
  if t.isAppOfArity ``Sum 2 then return ← mkAppM ``RSum #[← relation t.appFn!.appArg!, ← relation t.appArg!]
  if t.isAppOfArity ``Except 2 then return ← mkAppM ``RExcept #[← relation t.appFn!.appArg!, ← relation t.appArg!]
  if t.isAppOfArity ``PSigma 2 then return ← mkAppM ``RPSigma #[← relation t.appFn!.appArg!, ← famRel t.appArg!]
  if t.isAppOfArity ``ZMod 1 then return ← mkAppM ``RZ #[t.appArg!]
  if t.isAppOfArity ``KalaiLocalRootCRT.Tables 2 then
    let D := t.appFn!.appArg!
    let q ← famRel (mkApp (mkConst ``KalaiLocalRootProgram.Code) D)
    return mkApp3 (mkConst ``RTables) D q t.appArg!
  if t.isAppOfArity ``KalaiPhysicalFilter.LocalRoots 2 then
    return mkApp2 (mkConst ``RLocal) t.appFn!.appArg! t.appArg!
  if t.isAppOfArity ``KalaiExactCoin.Word 1 then return ← mkAppM ``RWord #[t.appArg!]
  if t.isConstOf ``BitMountKeyCode.Expr then return mkConst ``RE
  if t.isAppOfArity ``BitMountKeyCode.Expr.rec 4 then
    let a := t.getAppArgs
    let m ← lambdaTelescope a[2]! fun xs body => do
      unless body.isAppOfArity ``PProd 2 && xs.size == 4 do throwError "Unexpected key recursion type {body}"
      mkLambdaFVars #[xs[0]!] body.appFn!.appArg!.appFn!.appArg!
    return ← mkAppOptM ``REBelow #[m,← famRel m,a[3]!]
  if t.isAppOfArity ``BitMountKeyCode.Expr.below 2 then
    return ← mkAppOptM ``REBelow #[t.appFn!.appArg!,← famRel t.appFn!.appArg!,t.appArg!]
  if t.isConstOf ``Int then return mkConst ``RI
  if t.isConstOf ``Nat then return mkConst ``RN
  if t.isConstOf ``Bool then return mkConst ``RB
  if t.isAppOfArity ``Decidable 1 then return ← mkAppM ``RD #[t.appArg!]
  if t.isAppOfArity ``Fin 1 then return ← mkAppM ``RF #[t.appArg!]
  if t.isAppOfArity ``List 1 then return ← mkAppM ``RL #[← relation t.appArg!]
  if t.isAppOfArity ``Option 1 then return ← mkAppM ``RO #[← relation t.appArg!]
  if t.isAppOfArity ``Prod 2 then
    return ← mkAppM ``RP #[← relation t.appFn!.appArg!,← relation t.appArg!]
  if t.isAppOfArity ``Subtype 2 then
    return ← mkAppM ``RS #[← relation t.appFn!.appArg!,t.appArg!]
  if let .forallE n a b bi := t then
    let ra ← relation a
    return ← withLocalDecl n bi a fun x => do
      let bx := b.instantiate1 x
      let fam ← mkLambdaFVars #[x] bx
      let rb ← mkLambdaFVars #[x] (← relation bx)
      mkAppOptM ``BitXCode.Arrow #[a,fam,ra,rb]
  if let .const nm _ := t.getAppFn then
    let env ← getEnv
    let len := if isStructure env nm then (getStructureFields env nm).size else 0
    if taggedType nm && len == 0 then
      let ind ← getConstInfoInduct nm
      let us := t.getAppFn.constLevels!
      let pred := mkLambda `_ .default t (← mkArrow tree (mkSort .zero))
      let mut rel := mkApp (mkAppN (mkConst (mkRecName nm) (.succ .zero :: us)) t.getAppArgs) pred
      for ctor in ind.ctors, k in [:ind.ctors.length] do
        let c := mkAppN (mkConst ctor us) t.getAppArgs
        let handler ← forallTelescope (← inferType c) fun xs _ => do
          let parts ← xs.mapM fun x => do pure (mkApp (← relation (← inferType x)) x)
          mkLambdaFVars xs (moreFields (#[taggedPred k] ++ parts))
        rel := mkApp rel handler
      return rel
    if len > 0 && !(isClass (← getEnv) nm) then
      return ← withLocalDeclD `obj t fun x => do
        let mut out := mkLambda `_ .default tree (mkConst ``True)
        for j in [:len] do
          let field := mkProj nm (len-1-j) x
          let fR ← relation (← inferType field)
          out := mkApp2 (mkConst ``more) (mkApp fR field) out
        mkLambdaFVars #[x] out
  if let some v ← unfoldDefinition? t then return ← relation v
  throwError "No representation assigned to {t} (head {repr t.getAppFn})"

partial def famRel (q : Expr) : MetaM Expr := do
  let .forallE n dom _ bi ← whnf (← inferType q) | throwError "Expected motive"
  withLocalDecl n bi dom fun x => do mkLambdaFVars #[x] (← relation (mkApp q x))

end

structure Frame where
  x : Expr
  v : Expr
  h : Expr

def compileVar (x ρ : Expr) (ctx : List Frame) : MetaM Expr := do
  for f in ctx, i in [:ctx.length] do
    if f.x == x then
      let loc ← mkAppOptM ``lookup_frame #[mkRawNatLit i,f.v,ρ,← mkEqRefl f.v]
      return ← mkAppOptM ``Realizes.of_eval #[← inferType x,← relation (← inferType x),x,ρ,
        mkApp (mkConst ``BitXCode.index) (mkRawNatLit i),f.v,loc,f.h]
  throwError "Missing frame for {x}"

def direct (e ρ : Expr) : MetaM (Option Expr) := do
  let .const n _ := e.getAppFn | return none
  let a := e.getAppArgs
  let result ← match n, a.size with
    | ``Bool.true, 0 | ``Bool.false, 0 => mkAppM ``bool_val #[ρ,e]
    | ``SmallPart.Tree.rec, 1 => do
      let r ← forallBoundedTelescope (← inferType a[0]!) (some 2) fun xs _ => do
        mkLambdaFVars xs (← relation (mkAppN a[0]! xs))
      mkAppOptM ``tree_rec #[a[0]!,r,ρ]
    | ``SmallPart.Tree.one, 0 => mkAppM ``tree_one #[ρ]
    | ``SmallPart.Tree.prime, 0 => mkAppM ``tree_prime #[ρ]
    | ``SmallPart.Tree.power, 0 => mkAppM ``tree_power #[ρ]
    | ``SmallPart.Tree.exhausted, 0 => mkAppM ``tree_exhausted #[ρ]
    | ``SmallPart.Tree.split, 0 => mkAppM ``tree_split #[ρ]
    | ``Rat.num, 0 => mkAppM ``rat_num #[ρ]
    | ``Rat.den, 0 => mkAppM ``rat_den #[ρ]
    | ``Rat.ofInt, 0 => mkAppM ``rat_ofInt #[ρ]
    | ``Rat.divInt, 0 => mkAppM ``rat_divInt #[ρ]
    |  ``Rat.floor, 0 => mkAppM ``rat_floor #[ρ]
    | ``Rat.ceil, 0 => mkAppM ``rat_ceil #[ρ]
    | ``Rat.blt, 0 => mkAppM ``rat_blt #[ρ]
    | ``Rat.instDecidableLt, 0 => mkAppM ``rat_decLt #[ρ]
    | ``Rat.instDecidableLe, 0 => mkAppM ``rat_decLe #[ρ]
    | ``instDecidableEqRat, 0 => mkAppM ``rat_decEq #[ρ]
    | ``Rat.mk', 0 => mkAppM ``rat_mk #[ρ]
    | ``Rat.add, 0 => mkAppM ``rat_add #[ρ]
    | ``Rat.sub, 0 => mkAppM ``rat_sub #[ρ]
    | ``Rat.mul, 0 => mkAppM ``rat_mul #[ρ]
    | ``Rat.neg, 0 => mkAppM ``rat_neg #[ρ]
    | ``Rat.inv, 0 => mkAppM ``rat_inv #[ρ]
    | ``Rat.div, 0 => mkAppM ``rat_div #[ρ]
    | ``Rat.pow, 0 => mkAppM ``rat_pow #[ρ]
    | ``Rat.zpow, 0 => mkAppM ``rat_zpow #[ρ]
    | ``mkRat, 0 => mkAppM ``rat_mkRat #[ρ]
    | ``Rat.rec, 1 => mkAppOptM ``rat_rec #[a[0]!,← famRel a[0]!,ρ]
    | ``Nat.shiftLeft, 0 => mkAppM ``nat_shiftLeft #[ρ]
    | ``Nat.shiftRight, 0 => mkAppM ``nat_shiftRight #[ρ]
    | ``Nat.log2, 0 => mkAppM ``nat_log2 #[ρ]
    | ``Nat.land, 0 => mkAppM ``nat_land #[ρ]
    | ``Nat.ble, 0 => mkAppM ``nat_ble #[ρ]
    | ``Nat.powMod, 0 => mkAppM ``nat_powMod #[ρ]
    | ``Nat.gcd, 0 => mkAppM ``nat_gcd #[ρ]
    | ``Nat.divExact, 0 => mkAppM ``nat_divExact #[ρ]
    | ``Nat.size, 0 => mkAppM ``nat_size #[ρ]
    | ``Nat.binaryRec, 1 => mkAppOptM ``nat_binaryRec #[a[0]!,← famRel a[0]!,ρ]
    | ``Nat.log, 0 => mkAppM ``nat_log #[ρ]
    | ``Nat.clog, 0 => mkAppM ``nat_clog #[ρ]
    | ``Nat.sqrt, 0 => mkAppM ``nat_sqrt #[ρ]
    | ``Nat.bit, 0 => mkAppM ``nat_bit #[ρ]
    | ``Nat.bodd, 0 => mkAppM ``nat_bodd #[ρ]
    | ``Nat.div2, 0 => mkAppM ``nat_div2 #[ρ]
    | ``Nat.testBit, 0 => mkAppM ``nat_testBit #[ρ]
    | ``Nat.decidable_dvd, 0 => mkAppM ``nat_decidable_dvd #[ρ]
    | ``Finset.filter, 2 => mkAppM ``finset_filter #[← relation a[0]!,a[1]!,ρ]
    | ``Finset.card, 1 => mkAppM ``finset_card #[← relation a[0]!,ρ]
    | ``Multiset.card, 1 => mkAppM ``multiset_card #[← relation a[0]!,ρ]
    | ``List.range, 0 => mkAppM ``list_range #[ρ]
    | ``List.finRange, 0 => mkAppM ``list_finRange #[ρ]
    | ``Fin.fintype, 0 => mkAppM ``fin_fintype #[ρ]
    | ``Finset.range, 0 => mkAppM ``finset_range #[ρ]
    | ``Quot.mk, 2 => mkAppM ``quot_mk #[a[1]!,← relation a[0]!,ρ]
    | ``Quot.lift, 3 => mkAppM ``quot_lift #[a[1]!,← relation a[0]!,← relation a[2]!,ρ]
    | ``Multiset.ofList, 1 => mkAppM ``multiset_ofList #[← relation a[0]!,ρ]
    | ``Finset.mk, 1 => mkAppM ``finset_mk #[← relation a[0]!,ρ]
    | ``Finset.val, 1 => mkAppM ``finset_val #[← relation a[0]!,ρ]
    | ``Fintype.mk, 1 => mkAppM ``fintype_mk #[← relation a[0]!,ρ]
    | ``Fintype.elems, 1 => mkAppM ``fintype_elems #[← relation a[0]!,ρ]
    | ``Finset.univ, 1 => mkAppM ``finset_univ #[← relation a[0]!,ρ]
    | ``Decidable.intro, 1 => mkAppM ``dec_intro #[a[0]!,ρ]
    | ``Decidable.rec, 2 => mkAppOptM ``dec_rec #[a[0]!,a[1]!,← famRel a[1]!,ρ]
    | ``Int.subNatNat, 0 => mkAppM ``int_subNatNat #[ρ]
    | ``Int.add, 0 => mkAppM ``int_add #[ρ]
    | ``Int.sub, 0 => mkAppM ``int_sub #[ρ]
    | ``Int.mul, 0 => mkAppM ``int_mul #[ρ]
    | ``Int.pow, 0 => mkAppM ``int_pow #[ρ]
    | ``Int.ediv, 0 => mkAppM ``int_ediv #[ρ]
    | ``Int.emod, 0 => mkAppM ``int_emod #[ρ]
    | ``Int.divExact, 0 => mkAppM ``int_divExact #[ρ]
    | ``Int.decLt, 0 => mkAppM ``int_decLt #[ρ]
    | ``Int.decLe, 0 => mkAppM ``int_decLe #[ρ]
    | ``Int.decEq, 0 => mkAppM ``int_decEq #[ρ]
    | ``Int.decidableDvd, 0 => mkAppM ``int_decidableDvd #[ρ]
    | ``Int.rec, 1 => mkAppOptM ``int_rec #[a[0]!,← famRel a[0]!,ρ]
    | ``Int.ofNat, 0 => mkAppM ``int_ofNat #[ρ]
    | ``Int.negSucc, 0 => mkAppM ``int_negSucc #[ρ]
    | ``Int.natAbs, 0 => mkAppM ``int_natAbs #[ρ]
    | ``Int.toNat, 0 => mkAppM ``int_toNat #[ρ]
    | ``Int.negOfNat, 0 => mkAppM ``int_negOfNat #[ρ]
    | ``Int.neg, 0 => mkAppM ``int_neg #[ρ]
    | ``Int.sign, 0 => mkAppM ``int_sign #[ρ]
    | ``Nat.add, 0 => mkAppM ``nat_add #[ρ]
    | ``Nat.sub, 0 => mkAppM ``nat_sub #[ρ]
    | ``Nat.mul, 0 => mkAppM ``nat_mul #[ρ]
    | ``Nat.pow, 0 => mkAppM ``nat_pow #[ρ]
    | ``Nat.div, 0 => mkAppM ``nat_div #[ρ]
    | ``Nat.mod, 0 => mkAppM ``nat_mod #[ρ]
    | ``Nat.decEq, 0 => mkAppM ``nat_decEq #[ρ]
    | ``Nat.decLt, 0 => mkAppM ``nat_decLt #[ρ]
    | ``Nat.decLe, 0 => mkAppM ``nat_decLe #[ρ]
    | ``Nat.beq, 0 => mkAppM ``nat_beq #[ρ]
    | ``PUnit.unit, 0 => pure (mkApp (mkConst ``unit_elim e.constLevels!) ρ)
    | ``PProd.mk, 2 => mkAppM ``pp_mk #[← relation a[0]!,← relation a[1]!,ρ]
    | ``PProd.fst, 2 => mkAppM ``pp_left #[← relation a[0]!,← relation a[1]!,ρ]
    | ``PProd.snd, 2 => mkAppM ``pp_right #[← relation a[0]!,← relation a[1]!,ρ]
    | ``Subtype.val, 2 => mkAppM ``sub_val #[← relation a[0]!,a[1]!,ρ]
    | ``Subtype.mk, 2 => mkAppM ``sub_mk #[← relation a[0]!,a[1]!,ρ]
    | ``PUnit.rec, 1 => mkAppOptM ``unit_rec #[a[0]!,← famRel a[0]!,ρ]
    | ``ZMod.val, 0 => mkAppM ``zmod_val #[ρ]
    | ``ZMod.valMinAbs, 0 => mkAppM ``zmod_valMinAbs #[ρ]
    | ``Sum.inl, 2 => mkAppM ``sum_inl #[← relation a[0]!,← relation a[1]!,ρ]
    | ``Sum.inr, 2 => mkAppM ``sum_inr #[← relation a[0]!,← relation a[1]!,ρ]
    | ``Sum.rec, 3 => mkAppOptM ``sum_rec #[a[0]!,a[1]!,← relation a[0]!,← relation a[1]!,a[2]!,← famRel a[2]!,ρ]
    | ``Except.ok, 2 => mkAppM ``except_ok #[← relation a[0]!,← relation a[1]!,ρ]
    | ``Except.error, 2 => mkAppM ``except_error #[← relation a[0]!,← relation a[1]!,ρ]
    | ``Except.rec, 3 => mkAppOptM ``except_rec #[a[0]!,a[1]!,← relation a[0]!,← relation a[1]!,a[2]!,← famRel a[2]!,ρ]
    | ``PSigma.mk, 2 => mkAppM ``psigma_mk #[← relation a[0]!,← famRel a[1]!,ρ]
    | ``PSigma.fst, 2 => mkAppM ``psigma_fst #[← relation a[0]!,← famRel a[1]!,ρ]
    | ``PSigma.snd, 2 => mkAppM ``psigma_snd #[← relation a[0]!,← famRel a[1]!,ρ]
    | ``PSigma.rec, 3 => mkAppOptM ``psigma_rec #[a[0]!,a[1]!,← relation a[0]!,← famRel a[1]!,a[2]!,← famRel a[2]!,ρ]
    | ``ZMod.decidableEq, 0 => mkAppM ``zmod_decEq #[ρ]
    | ``ZMod.inv, 0 => mkAppM ``zmod_inv #[ρ]
    | ``WellFounded.fix, 3 => mkAppOptM ``wf_fix #[a[0]!,a[2]!,← relation a[0]!,a[1]!,← famRel a[1]!,ρ]
    | ``WellFounded.fixF, 3 => mkAppOptM ``wf_fixF #[a[0]!,a[1]!,← relation a[0]!,a[2]!,← famRel a[2]!,ρ]
    | ``Acc.rec, 3 => do
      let r ← forallBoundedTelescope (← inferType a[2]!) (some 2) fun xs _ => do
        mkLambdaFVars xs (← relation (mkAppN a[2]! xs))
      mkAppOptM ``acc_rec #[a[0]!,a[1]!,← relation a[0]!,a[2]!,r,ρ]
    | ``Fin.cases, 2 => mkAppOptM ``fin_cases #[a[0]!,a[1]!,← famRel a[1]!,ρ]
    | ``Fin.elim0, 1 => mkAppM ``fin_empty #[← relation a[0]!,ρ]
    | ``Fin.ofNat, 0 => mkAppM ``fin_ofNat #[ρ]
    | ``Fin.Internal.ofNat, 0 => mkAppM ``fin_internalOfNat #[ρ]
    | ``Fin.intCast, 0 => mkAppM ``fin_intCast #[ρ]
    | ``Fin.add, 0 => mkAppM ``fin_add #[ρ]
    | ``Fin.sub, 0 => mkAppM ``fin_sub #[ρ]
    | ``Fin.mul, 0 => mkAppM ``fin_mul #[ρ]
    | ``Fin.npow, 0 => mkAppM ``fin_pow #[ρ]
    | ``Fin.last, 0 => mkAppM ``fin_last #[ρ]
    | ``Nat.xgcd, 0 => mkAppM ``nat_xgcd #[ρ]
    | ``Nat.gcdA, 0 => mkAppM ``nat_gcdA #[ρ]
    | ``Nat.gcdB, 0 => mkAppM ``nat_gcdB #[ρ]
    | ``Int.gcdA, 0 => mkAppM ``int_gcdA #[ρ]
    | ``Int.gcdB, 0 => mkAppM ``int_gcdB #[ρ]
    | ``Fin.succ, 1 => mkAppM ``fin_succ #[a[0]!,ρ]
    | ``Fin.castSucc, 1 => mkAppM ``fin_castSucc #[a[0]!,ρ]
    | ``Fin.castAdd, 1 => mkAppM ``fin_castAdd #[a[0]!,ρ]
    | ``Fin.natAdd, 1 => mkAppM ``fin_natAdd #[a[0]!,ρ]
    | ``Fin.subNat, 1 => mkAppM ``fin_subNat #[a[0]!,ρ]
    | ``Fin.modNat, 1 => mkAppM ``fin_modNat #[a[0]!,ρ]
    | ``Fin.divNat, 1 => mkAppM ``fin_divNat #[a[0]!,ρ]
    | ``Fin.cast, 2 => mkAppM ``fin_cast #[a[0]!,a[1]!,ρ]
    | ``Fin.castLT, 2 => mkAppM ``fin_castLT #[a[0]!,a[1]!,ρ]
    | ``Fin.castLE, 2 => mkAppM ``fin_castLE #[a[0]!,a[1]!,ρ]
    | ``List.dedup, 1 => mkAppM ``list_dedup #[← relation a[0]!,ρ]
    | ``List.toFinset, 1 => mkAppM ``list_toFinset #[← relation a[0]!,ρ]
    | ``Multiset.dedup, 1 => mkAppM ``multiset_dedup #[← relation a[0]!,ρ]
    | ``Multiset.toFinset, 1 => mkAppM ``multiset_toFinset #[← relation a[0]!,ρ]
    | ``List.map, 2 => mkAppM ``list_map #[← relation a[0]!,← relation a[1]!,ρ]
    | ``Multiset.map, 2 => mkAppM ``multiset_map #[← relation a[0]!,← relation a[1]!,ρ]
    | ``Finset.image, 2 => mkAppM ``finset_image #[← relation a[0]!,← relation a[1]!,ρ]
    | ``BitMountKeyCode.Expr.word,0 => mkAppM ``expr_word #[ρ]
    | ``BitMountKeyCode.Expr.pair,0 => mkAppM ``expr_pair #[ρ]
    | ``BitMountKeyCode.Expr.rec,1 => mkAppOptM ``expr_rec #[a[0]!,← famRel a[0]!,ρ]
    | ``BitMountKeyCode.Expr.brecOn,1 => mkAppOptM ``expr_brec #[a[0]!,← famRel a[0]!,ρ]
    | ``Fin.decLt,1 => mkAppM ``fin_decLt #[a[0]!,ρ]
    | ``Fin.decLe,1 => mkAppM ``fin_decLe #[a[0]!,ρ]
    | ``instDecidableEqFin,1 => mkAppM ``fin_decEq #[a[0]!,ρ]
    | ``jacobiSym,0 => mkAppM ``jacobi #[ρ]
    | ``Fin.induction,2 => mkAppOptM ``fin_induction #[a[0]!,a[1]!,← famRel a[1]!,ρ]
    | ``Fin.succAbove,1 => mkAppM ``fin_succAbove #[a[0]!,ρ]
    | ``SmallPart.Tree.brecOn,1 => do
      let r ← forallBoundedTelescope (← inferType a[0]!) (some 2) fun xs _ => do
        mkLambdaFVars xs (← relation (mkAppN a[0]! xs))
      mkAppOptM ``tree_brec #[a[0]!,r,ρ]
    | ``List.take,1 => mkAppM ``list_take #[← relation a[0]!,ρ]
    | ``List.drop,1 => mkAppM ``list_drop #[← relation a[0]!,ρ]
    | ``List.length,1 => mkAppM ``list_length #[← relation a[0]!,ρ]
    | ``List.splitAt,1 => mkAppM ``list_splitAt #[← relation a[0]!,ρ]
    | ``List.get,1 => mkAppM ``list_get #[← relation a[0]!,ρ]
    | ``List.getD,1 => mkAppM ``list_getD #[← relation a[0]!,ρ]
    | ``List.mergeSort,1 => mkAppM ``list_mergeSort #[← relation a[0]!,ρ]
    | ``List.merge,1 => mkAppM ``list_merge #[← relation a[0]!,ρ]
    | ``List.get?Internal,1 => mkAppM ``list_getInternal #[← relation a[0]!,ρ]
    | ``List.pmap,3 => mkAppM ``list_pmap #[← relation a[0]!,← relation a[1]!,a[2]!,ρ]
    | ``List.zipWith,3 => mkAppM ``list_zipWith #[← relation a[0]!,← relation a[1]!,← relation a[2]!,ρ]
    | ``List.zip,2 => mkAppM ``list_zip #[← relation a[0]!,← relation a[1]!,ρ]
    | ``List.destutter,2 => mkAppM ``list_destutter #[← relation a[0]!,a[1]!,ρ]
    | ``List.destutter',2 => mkAppM ``list_destutter' #[← relation a[0]!,a[1]!,ρ]
    | ``List.append,1 => mkAppM ``list_append #[← relation a[0]!,ρ]
    | ``List.getLast,1 => mkAppM ``list_getLast #[← relation a[0]!,ρ]
    | ``List.getLast?,1 => mkAppM ``list_getLast? #[← relation a[0]!,ρ]
    | ``List.find?,1 => mkAppM ``list_find? #[← relation a[0]!,ρ]
    | ``List.findIdx,1 => mkAppM ``list_findIdx #[← relation a[0]!,ρ]
    | ``List.findSome?,2 => mkAppM ``list_findSome? #[← relation a[0]!,← relation a[1]!,ρ]
    | ``List.filterMap,2 => mkAppM ``list_filterMap #[← relation a[0]!,← relation a[1]!,ρ]
    | ``KalaiPhysicalFilter.joinLocal,0 => mkAppM ``kalai_joinLocal #[ρ]
    | ``Fin.rec, 2 => mkAppOptM ``fin_rec #[a[0]!,a[1]!,← famRel a[1]!,ρ]
    | ``Subtype.rec, 3 => mkAppOptM ``sub_rec #[a[0]!,← relation a[0]!,a[1]!,a[2]!,← famRel a[2]!,ρ]
    | ``Fin.val, 1 => mkAppM ``fin_val #[a[0]!,ρ]
    | ``Fin.mk, 1 => mkAppM ``fin_mk #[a[0]!,ρ]
    | ``Prod.rec, 3 => mkAppOptM ``prod_rec #[a[0]!,a[1]!,← relation a[0]!,← relation a[1]!,a[2]!,← famRel a[2]!,ρ]
    | ``Nat.zero, 0 => mkAppM ``nat_literal #[ρ,e]
    | ``Nat.succ, 0 => mkAppM ``nat_succ #[ρ]
    | ``Nat.pred, 0 => mkAppM ``nat_pred #[ρ]
    | ``Nat.rec, 1 => mkAppOptM ``nat_rec #[a[0]!,← famRel a[0]!,ρ]
    | ``Bool.rec, 1 => mkAppOptM ``bool_rec #[a[0]!,← famRel a[0]!,ρ]
    | ``List.rec, 2 => mkAppOptM ``list_rec #[a[0]!,← relation a[0]!,a[1]!,← famRel a[1]!,ρ]
    | ``Option.rec, 2 => mkAppOptM ``option_rec #[a[0]!,← relation a[0]!,a[1]!,← famRel a[1]!,ρ]
    | ``Option.none, 1 => mkAppM ``no_option #[← relation a[0]!,ρ]
    | ``Option.some, 1 => mkAppM ``some_option #[← relation a[0]!,ρ]
    | ``List.nil, 1 => mkAppM ``empty_list #[← relation a[0]!,ρ]
    | ``List.cons, 1 => mkAppM ``list_cons #[← relation a[0]!,ρ]
    | ``Prod.mk, 2 => mkAppM ``prod_mk #[← relation a[0]!,← relation a[1]!,ρ]
    | ``Prod.fst, 2 => mkAppM ``prod_left #[← relation a[0]!,← relation a[1]!,ρ]
    | ``Prod.snd, 2 => mkAppM ``prod_right #[← relation a[0]!,← relation a[1]!,ρ]
    | ``ite, 2 => mkAppM ``ite_rule #[← relation a[0]!,a[1]!,ρ]
    | ``dite, 2 => mkAppM ``dite_rule #[← relation a[0]!,a[1]!,ρ]
    | ``Decidable.decide, 1 => mkAppM ``decide_rule #[a[0]!,ρ]
    | _,_ => return none
  return some result

def getCode (pf : Expr) : MetaM Expr := do
  let ty := (← inferType pf).headBeta
  unless ty.isAppOfArity ``Realizes 5 do throwError "Unexpected translation type {ty}"
  return ty.appFn!.appArg!

def deltaRaw (e : Expr) : MetaM (Option Expr) := do
  if let .const n us := e.getAppFn then
    let ci ← getConstInfo n
    if let .defnInfo di := ci then
      return some (mkAppN (di.value.instantiateLevelParams di.levelParams us) e.getAppArgs).headBeta
  return none

def rewrap (e code ρ pf : Expr) : MetaM Expr := do
  let t ← inferType e
  return mkAppN (mkConst ``restore [← getLevel t]) #[t,← relation t,e,code,ρ,pf]

def dataStruct (env : Environment) (n : Name) : Bool :=
  isStructure env n && !isClass env n &&
    ! [``Prod,``PProd,``Fin,``Subtype,``Decidable,``PUnit,``Finset,``Fintype,``PSigma,``Rat].contains n

partial def asArrow (rel : Expr) : MetaM Expr := do
  let rel := rel.cleanupAnnotations.headBeta
  if rel.isAppOfArity ``BitXCode.Arrow 4 then return rel
  if let some v ← deltaRaw rel then return ← asArrow v
  let more ← whnfCore rel
  if more != rel then return ← asArrow more
  throwError "Not a function encoding: {rel}"

def useApp (f a ρ pf px : Expr) : MetaM Expr := do
  let ty := (← inferType pf).headBeta
  let rel ← asArrow ty.getAppArgs[1]!
  let vs := rel.getAppArgs
  let u ← getLevel vs[0]!
  let v ← getLevel (mkApp vs[1]! a)
  return mkAppN (mkConst ``Realizes.app [u,v]) (vs ++ #[f,a,ρ,← getCode pf,← getCode px,pf,px])

def constructorParts (xs : Array Expr) (tag? : Option Nat) : MetaM (Array Expr) := do
  let parts ← xs.mapM fun x => do pure (mkApp (← relation (← inferType x)) x)
  return (tag?.toArray.map taggedPred) ++ parts

def caseField (parts : Array Expr) (idx : Nat) (code ρ cert : Expr) : MetaM Expr := do
  let mut pf := cert
  let mut c := code
  for i in [:idx+1] do
    let rule := if i == idx then ``unpackL else ``unpackR
    pf := mkAppN (mkConst rule) #[parts[i]!,moreFields (parts.extract (i+1)),c,ρ,pf]
    c := mkApp (mkConst (if i == idx then ``T.fst else ``T.snd)) c
  return pf

def fieldCode (c : Expr) (i : Nat) : Expr := Id.run do
  let mut p := c
  for _ in [:i] do p := mkApp (mkConst ``T.snd) p
  return mkApp (mkConst ``T.fst) p

def eliminate (e ρ scrut : Expr) (branches : Array Expr) (ind : InductiveVal) : MetaM Expr := do
  let sc ← getCode scrut
  let a := e.getAppArgs
  let params := a.extract 0 ind.numParams
  let us := e.getAppFn.constLevels!.tail!
  let t := mkAppN (mkConst ind.name us) params
  let tagged := !(dataStruct (← getEnv) ind.name)
  let shift := if tagged then 1 else 0
  let mut codes := #[]
  for ctor in ind.ctors, pf in branches do
    let mut code ← getCode pf
    for i in [:(← getConstInfoCtor ctor).numFields] do
      code := mkApp2 (mkConst ``T.app) code (fieldCode sc (i+shift))
    codes := codes.push code
  let choices ← mkListLit tree codes.toList
  let tagCode := fieldCode sc 0
  let body := if tagged then mkApp2 (mkConst ``selectTag) tagCode choices else codes[0]!
  let src := e.appFn!
  let r ← relation t
  let motive ← withLocalDeclD `obj t fun x => do
    let y := mkApp src x
    let ty ← inferType y
    let H := mkAppN (mkConst ``Realizes [← getLevel t]) #[t,r,x,sc,ρ]
    let G := mkAppN (mkConst ``Realizes [← getLevel ty]) #[ty,← relation ty,y,body,ρ]
    mkLambdaFVars #[x] (← mkArrow H G)
  let mut elim := mkApp (mkAppN (mkConst (mkRecName ind.name) (.zero :: us)) params) motive
  for ctor in ind.ctors, k in [:ind.ctors.length] do
    let c := mkAppN (mkConst ctor us) params
    let pf ← forallTelescope (← inferType c) fun xs _ => do
      let x := mkAppN c xs
      let y := mkApp src x
      let parts ← constructorParts xs (if tagged then some k else none)
      let H := mkAppN (mkConst ``Realizes [← getLevel t]) #[t,r,x,sc,ρ]
      withLocalDeclD `hs H fun hs => do
        let mut pr := branches[k]!
        let mut f := a[ind.numParams+1+k]!
        for arg in xs, j in [:xs.size] do
          let proj ← caseField parts (j+shift) sc ρ hs
          let px ← rewrap arg (fieldCode sc (j+shift)) ρ proj
          pr ← useApp f arg ρ pr px
          f := mkApp f arg
        if tagged then
          let ht ← caseField parts 0 sc ρ hs
          let P := mkApp (← relation (← inferType y)) y
          pr := mkAppN (mkConst ``select_rule) #[P,tagCode,choices,mkRawNatLit k,ρ,ht,pr]
        mkLambdaFVars (xs.push hs) (← rewrap y body ρ pr)
    elim := mkApp elim pf
  return ← rewrap e body ρ (mkApp2 elim e.appArg! scrut)

def compose (outer inner : Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType inner) (some 1) fun xs _ => do
    mkLambdaFVars xs (mkApp outer (mkAppN inner xs)).headBeta

def plugArg (outer f x : Expr) : MetaM Expr := do
  withLocalDeclD `fn (← inferType f) fun u => mkLambdaFVars #[u] (mkApp outer (mkApp u x)).headBeta

partial def transportThrough (h F : Expr) (fuel : Nat := 16) : MetaM Expr := do
  let h := h.cleanupAnnotations.headBeta
  let p := h.getAppArgs
  let ty ← whnf (← inferType h)
  unless ty.isAppOfArity ``Eq 3 do throwError "Bad transport {ty}"
  let a := ty.getAppArgs
  if let some r ← observing? (famRel F) then
    return ← mkAppOptM ``BitXCode.rel_congr #[a[0]!,F,r,a[1]!,a[2]!,h]
  if fuel == 0 then throwError "Transport depth {h.getAppFn}"
  if h.isAppOfArity ``congrArg 6 then
    return ← transportThrough p[5]! (← compose F p[4]!) (fuel-1)
  if h.isAppOfArity ``congr 8 then
    let x ← transportThrough p[6]! (← plugArg F p[2]! p[4]!) (fuel-1)
    let y ← transportThrough p[7]! (← compose F p[3]!) (fuel-1)
    return ← mkAppM ``HEq.trans #[x,y]
  if h.isAppOfArity ``congrFun 6 || h.isAppOfArity ``congrFun' 6 then
    return ← transportThrough p[4]! (← plugArg F p[2]! p[5]!) (fuel-1)
  if h.isAppOfArity ``Eq.trans 6 then
    let x ← transportThrough p[4]! F (fuel-1)
    let y ← transportThrough p[5]! F (fuel-1)
    return ← mkAppM ``HEq.trans #[x,y]
  if h.isAppOfArity ``Eq.symm 4 then
    return ← mkAppM ``HEq.symm #[← transportThrough p[3]! F (fuel-1)]
  if a[1]! == a[2]! || h.isAppOf ``Eq.refl then
    return ← mkAppM ``HEq.refl #[← relation (mkApp F a[1]!)]
  if h.isAppOfArity ``id 2 then return ← transportThrough p[1]! F (fuel-1)
  if let .const n us := h.getAppFn then
    let ci ← getConstInfo n
    if let some val := ci.value? true then
      let v := (mkAppN (val.instantiateLevelParams ci.levelParams us) p).headBeta
      return ← transportThrough v F (fuel-1)
  throwError "Transport unavailable for {h.getAppFn}/{p.size} ⊢ {ty}"

def transport (h : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType h)
  let F := mkLambda `A .default ty.getAppArgs[0]! (mkBVar 0)
  transportThrough h F

def share (e ρ : Expr) (f : Expr → MetaM Expr) : MetaM Expr := do
  if !e.isConst || !e.constLevels!.isEmpty then return ← f ρ
  let n := e.constName!
  let pre := (← getEnv).asyncPrefix?.getD .anonymous
  let prog := pre ++ `XPrograms.code ++ n
  let proof := pre ++ `XPrograms.correct ++ n
  if (← getEnv).contains (`XPrograms.correct ++ n) then
    return mkApp (mkConst (`XPrograms.correct ++ n)) ρ
  if (← getEnv).contains proof then return mkApp (mkConst proof) ρ
  withFreshCache <| withNewMCtxDepth <| withLocalDeclD `inputEnv tree fun env => do
    try
      let pf ← instantiateMVars (← f env)
      let body ← getCode pf
      if body.hasFVar || body.hasMVar then return ← f ρ
      let ty ← inferType e
      let r ← relation ty
      let target := mkAppN (mkConst ``Realizes [← getLevel ty]) #[ty,r,e,mkConst prog,env]
      let type ← mkForallFVars #[env] target
      let value := ShareCommon.shareCommon (← mkLambdaFVars #[env] pf)
      unless (← getEnv).contains prog do
        addDecl <| .defnDecl { name := prog, levelParams := [], type := tree, value := body, hints := .regular 1, safety := .safe }
      addDecl <| .thmDecl { name := proof, levelParams := [], type, value }
      return mkApp (mkConst proof) ρ
    catch err => throwError "In {n}: {err.toMessageData}"

partial def compile (e ρ : Expr) (ctx : List Frame) (depth : Nat := 0) : MetaM Expr := do
  let compile := fun (e ρ : Expr) (ctx : List Frame) => do
    try compile e ρ ctx (depth+1)
    catch err =>
      if let .const nm _ := e.getAppFn then throwError "{nm}/{e.getAppNumArgs} {err.toMessageData}"
      else throw err
  let e := e.consumeMData
  if depth > 700 then throwError "Deep recursion on {e.getAppFn} ({e.getAppNumArgs})"
  if let .lit (.natVal _) := e then return ← mkAppM ``nat_literal #[ρ,e]
  if ← isProof e then return ← mkAppM ``erased #[e,ρ]
  if let some pf ← direct e ρ then return pf
  let leanEnv ← getEnv
  if let .const n _ := e.getAppFn then
    let a := e.getAppArgs
    if n == ``Eq.rec && a.size == 6 then
      let p ← compile a[3]! ρ ctx
      let r ← forallBoundedTelescope (← inferType a[2]!) (some 2) fun xs _ => do
        mkLambdaFVars xs (← relation (mkAppN a[2]! xs))
      return mkAppN (← mkConstWithFreshMVarLevels ``eq_rule >>= fun cn => do
        let univs := e.getAppFn.constLevels!
        pure (mkConst cn.constName! univs.reverse))
        #[a[0]!,a[1]!,a[2]!,r,a[3]!,a[4]!,a[5]!,← getCode p,ρ,p]
    let fold? := match n,a.size with
      | ``Finset.sup,4 => some (``finset_sup,true)
      | ``Finset.gcd,4 => some (``finset_gcd,true)
      | ``Finset.sum,3 => some (``finset_sum,false)
      | ``Finset.prod,3 => some (``finset_prod,false)
      | _,_ => none
    if let some (nm,swap) := fold? then
      let α := if swap then a[1]! else a[0]!
      let β := if swap then a[0]! else a[1]!
      let args := #[α,β] ++ a.extract 2 ++ #[← relation α,← relation β,ρ]
      let base ← mkAppOptM nm (args.map some)
      let (op,z) ← forallBoundedTelescope (← inferType base) (some 4) fun xs _ => do
        return ((← inferType xs[2]!).getAppArgs[2]!, (← inferType xs[3]!).getAppArgs[2]!)
      let pop ← compile op ρ ctx
      let pz ← compile z ρ ctx
      return mkAppN base #[← getCode pop,← getCode pz,pop,pz]
    if [``GetElem.getElem,``GetElem?.getElem?].contains n && a.size == 5 && a[0]!.isAppOfArity ``List 1 && a[1]!.isConstOf ``Nat then
      let rule := if n == ``GetElem.getElem then ``list_getElem else ``list_getElem?
      return ← mkAppM rule #[← relation a[0]!.appArg!,ρ]
    if n == ``NativeProbeOrderedAssembly.seq && a.size == 2 then
      let v ← compile a[0]! ρ ctx
      return mkAppN (mkConst ``ordered_seq e.getAppFn.constLevels!) #[a[0]!,a[1]!,← famRel a[1]!,← getCode v,ρ,v]
    if (n == ``BitProbePaidLoops.seq || n == ``BitProbePaidLoops.family) && a.size == 2 then
      let v ← compile a[0]! ρ ctx
      return mkAppN (mkConst (if n == ``BitProbePaidLoops.seq then ``paid_seq else ``paid_family)) #[a[0]!,a[1]!,← famRel a[1]!,← getCode v,ρ,v]
    let bounded? := match n,a.size with
      | ``Nat.decidableBallLT,3 => some ``nat_ball_lt
      | ``Nat.decidableExistsLT',3 => some ``nat_exists_lt_dependent
      | ``Nat.decidableExistsLT,3 => some ``nat_exists_lt
      | ``Nat.decidableForallFin,3 => some ``fin_forall
      | ``Nat.decidableExistsFin,3 => some ``fin_exists
      | _,_ => none
    if let some nm := bounded? then
      let args := if n == ``Nat.decidableExistsLT then #[a[2]!,a[0]!,a[1]!] else a
      let b ← compile args[0]! ρ ctx
      let p ← compile args[2]! ρ ctx
      return mkAppN (mkConst nm) (args ++ #[ρ,← getCode b,← getCode p,b,p])
    let z? := match n,a.size with
      | ``Nat.cast,2 => some ``zmod_natCast
      | ``Int.cast,2 => some ``zmod_intCast
      | ``OfNat.ofNat,3 => if a[1]!.rawNatLit? == some 1 then some ``zmod_one
          else if a[1]!.rawNatLit? == some 0 then some ``zmod_zero else none
      | ``HAdd.hAdd,4 | ``Add.add,2 => some ``zmod_add
      | ``HMul.hMul,4 | ``Mul.mul,2 => some ``zmod_mul
      | ``HSub.hSub,4 | ``Sub.sub,2 => some ``zmod_sub
      | ``HPow.hPow,4 => some ``zmod_pow
      | ``Neg.neg,2 => some ``zmod_neg
      | _,_ => none
    if let some nm := z? then
      if a[0]!.isAppOfArity ``ZMod 1 then
        let modulus := a[0]!.appArg!
        let pf ← mkAppM nm #[ρ]
        let px ← compile modulus ρ ctx
        return ← useApp (← inferType pf).getAppArgs[2]! modulus ρ pf px
    if [``Eq.mpr,``cast,``Eq.mp].contains n && a.size == 3 then
      let u ← getLevel a[0]!
      let name := if n == ``Eq.mpr then ``mpr_rule else ``cast_rule
      let eq ← transport a[2]!
      return mkAppN (mkConst name [u]) #[a[0]!,a[1]!,← relation a[0]!,← relation a[1]!,a[2]!,eq,ρ]
    if n == ``False.rec && a.size == 2 then
      let t ← inferType e
      return mkAppN (mkConst ``impossible [← getLevel t]) #[t,← relation t,e,a[1]!,ρ]
    if let some (.recInfo recInfo) := leanEnv.find? n then
      let nm := recInfo.getMajorInduct
      if taggedType nm || dataStruct leanEnv nm then
        let ind ← getConstInfoInduct nm
        let len := ind.numParams + 1 + ind.ctors.length + 1
        if a.size == len then
          let scrut ← compile a.back! ρ ctx
          let bs ← (a.extract (ind.numParams+1) (len-1)).mapM fun b => compile b ρ ctx
          return ← eliminate e ρ scrut bs ind
        if a.size ≥ ind.numParams+1 && a.size < len then
          return ← compile (← etaExpand e) ρ ctx
    if let some (.ctorInfo c) := leanEnv.find? n then
      let tagged := taggedType c.induct && !dataStruct leanEnv c.induct
      let generic := dataStruct leanEnv c.induct || tagged
      if generic && a.size ≥ c.numParams && a.size < c.numParams + c.numFields then
        return ← compile (← etaExpand e) ρ ctx
      if generic && e.getAppNumArgs == c.numParams + c.numFields then
        let mut code := mkApp (mkConst ``T.literal) (mkConst ``T.nil)
        let mut pred := mkLambda `_ .default tree (mkConst ``True)
        let mut cert := mkApp (mkConst ``pack_empty) ρ
        for arg in (e.getAppArgs.extract c.numParams).reverse do
          let pr ← compile arg ρ ctx
          let body ← getCode pr
          let P := mkApp (← relation (← inferType arg)) arg
          cert := mkAppN (mkConst ``pack) #[P,pred,body,code,ρ,pr,cert]
          pred := mkApp2 (mkConst ``more) P pred
          code := mkApp2 (mkConst ``T.mk) body code
        if tagged then
          let k := mkRawNatLit c.cidx
          let pr := mkApp2 (mkConst ``tag_rule) k ρ
          let body := mkApp (mkConst ``T.literal) (mkApp (mkConst ``T.tag) k)
          cert := mkAppN (mkConst ``pack) #[taggedPred c.cidx,pred,body,code,ρ,pr,cert]
          code := mkApp2 (mkConst ``T.mk) body code
        return ← rewrap e code ρ cert
    if let some p := leanEnv.getProjectionFnInfo? n then
      if e.getAppNumArgs == p.numParams+1 && dataStruct leanEnv (leanEnv.getProjectionStructureName? n).get! then
        let proj := e.appFn!
        let arg := e.appArg!
        let pf ← compile (← deltaRaw proj).get! ρ ctx
        let px ← compile arg ρ ctx
        return ← useApp proj arg ρ pf px
  if let some pr ← reduceProjOf? e (fun n => isClass leanEnv n) then
    if let .proj .. := pr.getAppFn then
      if let some fn ← reduceProj? pr.getAppFn then
        return ← compile (mkAppN fn pr.getAppArgs).headBeta ρ ctx
  match e with
  | .fvar _ => compileVar e ρ ctx
  | .lam n a b bi =>
    let code ← mkFreshExprMVar tree
    withLocalDecl n bi a fun x => do
      let bx := b.instantiate1 x
      let r ← relation a
      let t ← inferType bx
      let s ← mkLambdaFVars #[x] (← relation t)
      let family ← mkLambdaFVars #[x] t
      withLocalDeclD `value tree fun v => withLocalDeclD `represented (mkApp2 r x v) fun h => do
        let inner := mkApp2 (mkConst ``T.pair) v (mkApp2 (mkConst ``T.pair) code ρ)
        let pr ← compile bx inner (⟨x,v,h⟩::ctx)
        let body ← getCode pr
        unless ← isDefEq code body do throwError "Non-uniform program at {e}"
        let proof ← mkLambdaFVars #[x,v,h] (← instantiateMVars pr)
        return mkAppN (mkConst ``Realizes.lam [← getLevel t, ← getLevel a]) #[a,family,r,s,e,ρ,body,proof]
  | .letE n ty val b _ =>
    if (← isProp ty) || (← forallTelescope ty (fun _ u => pure u.isSort)) then
      return ← compile (b.instantiate1 val) ρ ctx
    let t ← inferType e
    let s ← relation t
    let r ← relation ty
    let px ← compile val ρ ctx
    let code ← mkFreshExprMVar tree
    withLetDecl n ty val fun x => do
      withLocalDeclD `value tree fun v => withLocalDeclD `represented (mkApp2 r x v) fun h => do
        let inner := mkApp2 (mkConst ``T.pair) v (mkApp2 (mkConst ``T.pair) code ρ)
        let pr ← compile (b.instantiate1 x) inner (⟨x,v,h⟩::ctx)
        let body ← getCode pr
        unless ← isDefEq code body do throwError "Non-uniform let at {n}"
        let proof ← mkLambdaFVars #[x,v,h] (← instantiateMVars pr) (generalizeNondepLet := false)
        return mkAppN (mkConst ``let_rule [← getLevel ty,← getLevel t])
          #[ty,t,r,s,val,e,← getCode px,body,ρ,px,proof]
  | .app f x =>
    if f.isLambda then return ← compile e.headBeta ρ ctx
    if e.getAppFn.isConst && [`BitSparsePaidFold.next,`BitSparsePaidFold.widen,`BitSparsePaidFold.castValue,`BitMountArchive.mount,`BitMountCompact.compact,`BitMountCompact.search,`BitMountCompact.keys,`LateOpenedFieldColumns.ofDraw,`FifthIncomingPublic.BaseFamily.form].contains e.getAppFn.constName! then
      if (← whnf (← inferType f)).binderInfo.isImplicit then
        if let some v ← deltaRaw e then return ← compile v ρ ctx
    unless ← isProof x do
      let tx ← inferType x
      if (tx.getAppFn.isConst && isClass leanEnv tx.getAppFn.constName! && !tx.isAppOf ``Decidable && !tx.isAppOf ``Fintype) || (← forallTelescope tx (fun _ ty => pure ty.isSort)) then
        if let some v ← deltaRaw e then return ← compile v ρ ctx
        throwError "Unsupported type argument {e}"
    let pf ← compile f ρ ctx
    let px ← compile x ρ ctx
    useApp f x ρ pf px
  | .proj n i x =>
    if !dataStruct leanEnv n && ! [``Prod,``PProd].contains n then
      if let some pr ← reduceProj? e then return ← compile pr ρ ctx
    let ty ← whnf (← inferType x)
    if [``Prod,``PProd].contains n then
      let pr := if n == ``Prod then (if i == 0 then ``Prod.fst else ``Prod.snd)
                else (if i == 0 then ``PProd.fst else ``PProd.snd)
      return ← compile (mkAppN (mkConst pr ty.getAppFn.constLevels!) (ty.getAppArgs.push x)) ρ ctx
    if dataStruct leanEnv n then
      let mut pr ← compile x ρ ctx
      let mut code ← getCode pr
      let mut rel := (mkApp (← relation ty) x).headBeta
      for j in [:i+1] do
        unless rel.isAppOfArity ``more 2 do throwError "Missing field {j} of {n}"
        let rule := if j == i then ``unpackL else ``unpackR
        pr := mkAppN (mkConst rule) #[rel.appFn!.appArg!,rel.appArg!,code,ρ,pr]
        rel := rel.appArg!
        code := mkApp (mkConst (if i == j then ``T.fst else ``T.snd)) code
      return ← rewrap e code ρ pr
    throwError "Projection {n} {i} on {x}"
  | .const .. =>
    if let some v ← deltaRaw e then return ← share e ρ fun env => compile v env []
    throwError "No primitive for {e}"
  | _ => throwError "Unsupported expression {e}"

elab "tree_realize" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  unless type.isAppOfArity ``Realizes 5 do throwError "Expected a Realizes target"
  let pf ← withTransparency .all <| compile type.appFn!.appFn!.appArg! type.appArg! []
  let pf ← instantiateMVars pf
  unless ← withTransparency .all <| isDefEq (← inferType pf) type do
    throwError "Generated proof has type {← inferType pf}, expected {type}"
  goal.assign pf
  replaceMainGoal []

/-- Check closed definitions in the command context. Sharing their
certificates avoids unfolding the same calls at each use site. -/
def certify (ns : List Name) : MetaM Unit := do
  for n in ns do
    let pf ← withTransparency .all <| compile (mkConst n) (mkConst ``T.nil) []
    let pf ← instantiateMVars pf
    if pf.hasMVar then throwError "Unresolved certificate for {n}"
    match Lean.Kernel.check (← getEnv) (← getLCtx) pf with
    | .ok _ => pure ()
    | .error err => throwKernelException err

end XCompile

elab "x_proof" : tactic => withMainContext do
  let g ← getMainGoal
  let pred := (← g.getType).appArg!
  let c ← mkFreshExprMVar XCompile.tree
  let m ← mkFreshExprMVar (mkApp pred c).headBeta
  g.assign (← mkAppOptM ``Exists.intro #[XCompile.tree,pred,c,m])
  replaceMainGoal [m.mvarId!]
  evalTactic (← `(tactic| (intro ρ; tree_realize)))
