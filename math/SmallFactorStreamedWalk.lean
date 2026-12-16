module

public import SmallFactorStreamedTrials
public import SmallFactorFairTree

@[expose] public section

/-! Astra 6.2. The finite tree semantics agrees with sequential execution.
Only the current trial is decoded and checked. The right child begins at
the exact tape suffix returned by its left sibling. -/
noncomputable section
namespace SmallFactorStreamedWalk
open SmallFactorStreamedTrials SmallFactorFairBlocks SmallFactorFairTree SmallFactorBranch
open SmallFactorPreparation SmallFactorDispatcher SmallFactorTreeGuarantee SmallFactorTreePrice
open GuardedCantorRecognition GuardedCantorArithmetic
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw

theorem compose_map (p : Input α) (f : α→β) (g : β→γ) :
    transform (transform p f) g=transform p (fun x=>g (f x)) := by
  funext w;cases h : p w with
  | none=>simp [transform,thenRead,h]
  | some pair=>rcases pair with ⟨x,rest⟩;simp [transform,thenRead,h,ret]

def skip (a y L : ℕ) (v : α) : Input α :=
  let r:=tuple (digitInput a.size) 8
  let n:=SmallPart.trials (cutoffBits y) L
  transform (scan r (fun _=>none) n (some v)) (fun z=>z.getD v)

theorem skip_agrees (a y L : ℕ) (v : α) :
    transform (block a y L).read (fun _=>v)=skip a y L v := by
  unfold block skip
  dsimp only
  rw [tuple_agrees,tuple_agrees,digit_agrees,←scan_agrees,compose_map]
  rfl

def node (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ) (pos : 0<a) :
    Input (Outcome a) :=
  match SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh) a (cutoff y) pos with
  | .one h=>skip a y L (.one h)
  | .prime h=>skip a y L (.prime h)
  | .divide d=>skip a y L (.divide d)
  | .compress v=>skip a y L (.compress v)
  | .curves big _=>
    letI : NeZero a:=⟨by omega⟩
    letI : Fact (1<a):=⟨big⟩
    transform (physical a y L) (fun z=>match z with
      | some d=>Outcome.divide d | none=>Outcome.exhausted big)

theorem node_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ) (p : 0<a) :
    (mapped (block a y L) (SmallFactorLiteralPrepare.next rh grh a y L p)).read=node rh grh a y L p := by
  rw [read_map]
  unfold node SmallFactorLiteralPrepare.next
  cases SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
    (NativeLiteralPrimeTest.correct rh grh) a (cutoff y) p with
  | one h=>exact skip_agrees _ _ _ _
  | prime h=>exact skip_agrees _ _ _ _
  | divide d=>exact skip_agrees _ _ _ _
  | compress v=>exact skip_agrees _ _ _ _
  | curves big neg=>
    letI : NeZero a:=⟨by omega⟩
    letI : Fact (1<a):=⟨big⟩
    dsimp only
    rw [←SmallFactorStreamedTrials.agrees,read_map,compose_map]
    rfl

def afterInput {a : ℕ} (kid : (v : ℕ)→0<v→Input (SmallPart.Tree v)) :
    Outcome a→Input (SmallPart.Tree a)
  | .one eq=>ret (eq ▸ SmallPart.Tree.one)
  | .prime hp=>ret (.prime a (checkedPrime hp))
  | .exhausted big=>ret (.exhausted a big)
  | .divide d=>
    let f:=divideFacts d
    thenRead (kid d.val (by have :=d.property.1;omega)) fun l=>
      transform (kid (a/d.val) (by omega)) (joined d l)
  | .compress w=>transform (kid w.base (by have :=w.base_ge;omega)) (powered w)

def execute (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L : ℕ) :
    (h a : ℕ)→0<a→Input (SmallPart.Tree a)
  | 0,a,p=>ret (leaf a p)
  | h+1,a,p=>
    if one : a=1 then ret (one ▸ SmallPart.Tree.one) else
    thenRead (node rh grh a y L p) (afterInput (execute rh grh y L h))

theorem read_fused (r : Reader α) (f : α→β) (g : β→Reader γ) :
    (r.bind (fun a=>g (f a))).read=thenRead (mapped r f).read (fun b=>(g b).read) := by
  rw [read_bind,read_map]
  funext w;cases h : r.read w with
  | none=>simp [thenRead,transform,h]
  | some pair=>rcases pair with ⟨v,rest⟩;simp [thenRead,transform,h,ret]

theorem agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L h a : ℕ) (p : 0<a) :
    (walk rh grh y L h a p).read=execute rh grh y L h a p := by
  induction h generalizing a with
  | zero=>rfl
  | succ h ih=>
    rw [walk,execute]
    split
    · rfl
    · rw [read_fused,node_agrees]
      apply congrArg (thenRead _)
      funext v
      cases v with
      | one eq=>rfl
      | prime hp=>rfl
      | exhausted big=>rfl
      | divide d=>simp only [after,afterInput,read_bind,read_map,ih]
      | compress z=>simp only [after,afterInput,read_map,ih]

end SmallFactorStreamedWalk
set_option linter.hashCommand false in
#print axioms SmallFactorStreamedWalk.agrees
