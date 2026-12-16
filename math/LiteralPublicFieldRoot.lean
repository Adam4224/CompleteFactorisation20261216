module

public import LiteralPublicSquare
public import PublicReconstructionGuards
public import MainInternalChildLoop

@[expose] public section

/-! Astra 6.2. The modular field contribution is computed from the
returned integer word. Unit checks reveal only a verified proper gcd. -/
namespace LiteralPublicFieldRoot
open LiteralPublicOrder LiteralPublicSquare
open Polynomial MainInternalChildLoop
open scoped Polynomial
set_option maxHeartbeats 5800000
set_option maxRecDepth 17000

def evaluate {N : ℕ} (m : ZMod N) : Word → ZMod N
  | [] => 0
  | a::as => a+m*evaluate m as

theorem evaluate_eq {N : ℕ} (m : ZMod N) (p : Word) :
    evaluate m p=aeval m (value p) := by
  induction p with
  | nil => simp [evaluate,value]
  | cons a as ih =>
    simp only [evaluate,value,ih,map_add,map_mul,aeval_X,Polynomial.aeval_C,
      Int.coe_castRingHom]
    exact congrArg (fun x : ZMod N => x+m*aeval m (value as)) (map_intCast (algebraMap ℤ (ZMod N)) a).symm

def unitGuard {N : ℕ} {W : Type*} (x : ZMod N) (next : Unit→Outcome N W) : Outcome N W :=
  let d := x.val.gcd N
  if d=1 then next ()
  else if h : 1<d ∧ d<N ∧ d∣N then .factor d h
  else .failed

theorem unitGuard_unit {N : ℕ} [NeZero N] {W : Type*}
    (x : ZMod N) (next : Unit→Outcome N W) (h : IsUnit x) : unitGuard x next=next () := by
  have cp : x.val.Coprime N := (ZMod.isUnit_iff_coprime _ _).mp (by simpa only [ZMod.natCast_zmod_val] using h)
  simp only [unitGuard,if_pos (Nat.coprime_iff_gcd_eq_one.mp cp)]

def answer {N : ℕ} (low p v : Word) (m : ZMod N) : Outcome N (ZMod N) :=
  if evaluate m (low++[1])=0 then
    let delta := evaluate m (derivativeWord low)
    let den := evaluate m v
    unitGuard delta fun _ =>
      unitGuard den fun _ =>
        match recoverPrepared low p with
        | none => .failed
        | some a => .row (evaluate m a * delta⁻¹ * den⁻¹)
  else .failed

noncomputable def reference {N : ℕ} (g : ℤ[X]) (hg : g.Monic) (p v : ℤ[X]) (m : ZMod N) :
    Option (ZMod N) :=
  (PublicRootSearch.recover hg p).map fun a=>
    aeval m (PublicRootSearch.reduced hg a) * (aeval m (derivative g))⁻¹ * (aeval m v)⁻¹

theorem eval_same {N : ℕ} {g p q : ℤ[X]} {m : ZMod N} (root : aeval m g=0)
    (h : AdjoinRoot.mk g p=AdjoinRoot.mk g q) : aeval m p=aeval m q := by
  have dvd := (AdjoinRoot.mk_eq_mk.mp h)
  simpa only [map_sub,sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero dvd root

theorem target_same {g p q : ℤ[X]} (hg : g.Monic) (h : AdjoinRoot.mk g p=AdjoinRoot.mk g q) :
    PublicRootSearch.target hg p=PublicRootSearch.target hg q := by
  simpa only [PublicRootSearch.target,map_mul] using
    congrArg (fun r=>(AdjoinRoot.mk g ((derivative g)^2))*r) h

theorem answer_reference {N : ℕ} [NeZero N] {g : ℤ[X]} (hg : g.Monic)
    (binary : Irreducible (BinaryFieldTargets.bin g)) (dg : 2≤g.natDegree)
    (low p v : Word) (m : ZMod N) (U V : ℤ[X]) (clock : modulus low=g)
    (width : p.length=low.length)
    (pa : AdjoinRoot.mk g (value p)=AdjoinRoot.mk g U)
    (va : AdjoinRoot.mk g (value v)=AdjoinRoot.mk g V)
    (root : aeval m g=0) (du : IsUnit (aeval m (derivative g))) (vu : IsUnit (aeval m V))
    (binaryUnit : OrderResidues.reduce g 2 (PublicRootSearch.target hg U)≠0)
    (old : ZMod N) (returned : reference g hg U V m=some old) :
    ∃ now, answer low p v m=.row now ∧ (now=old ∨ now= -old) := by
  subst g
  let g := modulus low
  let mon : g.Monic := (modulus_lead low).2
  have pos : 0<low.length := by
    have h : 2≤low.length := (modulus_degree low) ▸ dg
    omega
  letI : Fact (Irreducible (BinaryFieldTargets.bin g)) := ⟨binary⟩
  cases oldRaw : PublicRootSearch.recover hg U with
  | none => simp [reference,oldRaw] at returned
  | some a =>
    have oldSquare : a^2=PublicRootSearch.target hg U := PublicRootSearch.sound hg U a oldRaw
    have targetEq : PublicRootSearch.target mon (value p)=PublicRootSearch.target hg U :=
      target_same mon pa
    have bUnit : OrderResidues.reduce g 2 (PublicRootSearch.target mon (value p))≠0 := by
      rw [targetEq]
      exact binaryUnit
    have alive := prepared_complete low p pos dg width bUnit ⟨a,oldSquare.trans targetEq.symm⟩
    cases nowRaw : recoverPrepared low p with
    | none => simp only [nowRaw,Option.isSome_none,Bool.false_eq_true] at alive
    | some w =>
      obtain ⟨_,wSquare⟩ := prepared_sound low p w pos nowRaw
      have signs := root_sign low binary (inOrder low w) a (wSquare.trans (targetEq.trans oldSquare.symm))
      have evalV := (evaluate_eq m v).trans (eval_same root va)
      have evalD := (evaluate_eq m (derivativeWord low)).trans (congrArg (aeval m) (derivative_value low))
      have rootTest : evaluate m (low++[1])=0 := by
        rw [evaluate_eq,value_append,C_1,mul_one]
        exact root
      refine ⟨evaluate m w * (aeval m (derivative g))⁻¹ * (aeval m V)⁻¹,?_,?_⟩
      · rw [answer,if_pos rootTest,evalD,evalV,unitGuard_unit _ _ du,unitGuard_unit _ _ vu,nowRaw]
      · let ref := PublicRootSearch.reduced hg a
        have refmk : AdjoinRoot.mk g ref=a := AdjoinRoot.mk_leftInverse _ _
        have refval : aeval m ref * (aeval m (derivative g))⁻¹ * (aeval m V)⁻¹ = old := by
          exact Option.some.inj (by simpa only [reference,oldRaw,Option.map_some,ref] using returned)
        rw [←refval,evaluate_eq]
        rcases signs with e|e
        · left
          rw [eval_same root (e.trans refmk.symm)]
        · right
          have neg : AdjoinRoot.mk g (value w)=AdjoinRoot.mk g (-ref) := by
            rw [map_neg,refmk]
            exact e
          rw [eval_same root neg,map_neg]
          ring

end LiteralPublicFieldRoot
set_option linter.hashCommand false in
#print axioms LiteralPublicFieldRoot.answer_reference
