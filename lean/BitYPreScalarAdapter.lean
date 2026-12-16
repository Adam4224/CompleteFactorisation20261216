module

public import BitYPreScalarRel
public import BitYCertifiedStep
public import BitXCodeZMod

@[expose] public section

/-! Link the direct scalar loop using the certified dense addition. The
returned relation is the one used by the generated Cantor stages. -/
noncomputable section
namespace BitYPre

open BitXCode GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseStep (Pair addPoint)

abbrev PairRel (n : ℕ) : Rel (Pair n) := fun a =>
  more (RL (RZ n) a.u) (more (RL (RZ n) a.v) fun _ => True)

abbrev AddRel : Rel (∀ {n : ℕ}, Dense (ZMod n) → Pair n → Pair n → Result (Pair n)) :=
  Arrow RN (fun n => Arrow (RL (RZ n)) (fun _ => Arrow (PairRel n) (fun _ =>
    Arrow (PairRel n) (fun _ => RResult (PairRel n)))))

abbrev ScalarRel : Rel (∀ {n : ℕ}, Dense (ZMod n) → Pair n → ℕ → Result (Pair n)) :=
  Arrow RN (fun n => Arrow (RL (RZ n)) (fun _ => Arrow (PairRel n) (fun _ =>
    Arrow RN (fun _ => RResult (PairRel n)))))

def identityTreeCode (N : T) : T :=
  let one := T.app (.app zmodNatCastCode N) (.literal (num 1))
  .mk (.literal (.tag 0)) (.mk (.mk (.mk one (.literal .nil)) (.literal (.pair .nil .nil))) (.literal .nil))

def scalarBodyCode (add : T) : T :=
  let f := T.app (.app add (index 3)) (index 2)
  let cap := T.mk f (.mk (index 1) (identityTreeCode (index 3)))
  .app (.mk (.literal scalarLoop) cap) .arg

def scalarCode (add : T) : T := .lam (.lam (.lam (.lam (scalarBodyCode add))))

noncomputable def cantorScalarCode : T := scalarCode YPrograms.code.BitCantorDenseStep.addPoint

theorem scalar_eq (n : ℕ) (f : Dense (ZMod n)) (a : Pair n) (k : ℕ) :
    scalarResult (addPoint f) (BitCantorDenseScalar.identity n) a k = BitCantorDenseScalar.power f a k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [scalarResult,BitCantorDenseScalar.power]
    by_cases zero : k=0
    · simp only [ite_eq_left zero]
    · rw [ite_eq_right zero,ite_eq_right zero,ih k.div2 (Nat.binaryRec_decreasing zero)]

theorem identity_tree {N ρ : T} {n : ℕ} (h : Realizes RN n N ρ) :
    Realizes (RResult (PairRel n)) (.ok (BitCantorDenseScalar.identity n)) (identityTreeCode N) ρ := by
  have one := ((zmod_natCast ρ).app h).app (show Realizes RN 1 (.literal (num 1)) ρ from ⟨_,.literal,rfl⟩)
  obtain ⟨v,ev,repr⟩ := one
  refine ⟨_,.mk .literal (.mk (.mk (.mk ev .literal) .literal) .literal),?_⟩
  have oneRepr : RZ n 1 v := by simpa only [Nat.cast_one] using repr
  exact ⟨rfl,⟨⟨⟨v,.nil,rfl,oneRepr,rfl⟩,rfl,trivial⟩,trivial⟩⟩

theorem scalar_rule_for {add : T} (addSpec : ∀ ρ, Realizes AddRel (@BitCantorDenseStep.addPoint) add ρ)
    (ρ : T) : Realizes ScalarRel (@BitCantorDenseScalar.power) (scalarCode add) ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro f fTree hf
  apply Realizes.lam
  intro a aTree ha
  apply Realizes.lam
  rintro k _ rfl
  let body := scalarBodyCode add
  let frame (x b tail : T) := T.pair x (.pair b tail)
  let env := frame (num k) body (frame aTree (.lam body)
    (frame fTree (.lam (.lam body)) (frame (num n) (.lam (.lam (.lam body))) ρ)))
  have number : Realizes RN n (index 3) env := ⟨_,lookup_frame 3 (num n) rfl,rfl⟩
  have poly : Realizes (RL (RZ n)) f (index 2) env := ⟨_,lookup_frame 2 fTree rfl,hf⟩
  have base : Eval (index 1) env aTree := lookup_frame 1 aTree rfl
  obtain ⟨op,operation,calls⟩ := (((addSpec env).app number).app poly)
  obtain ⟨unit,unitEval,unitRepr⟩ := identity_tree number
  obtain ⟨out,run,answer⟩ := scalar_rel unitRepr ha calls k
  rw [scalar_eq] at answer
  exact ⟨out,.app (.mk .literal (.mk operation (.mk base unitEval))) .arg run,answer⟩

theorem scalar_rule (ρ : T) : Realizes ScalarRel (@BitCantorDenseScalar.power) cantorScalarCode ρ :=
  scalar_rule_for YPrograms.correct.BitCantorDenseStep.addPoint ρ

end BitYPre

set_option linter.hashCommand false in
#print axioms BitYPre.scalar_rule
