module

public import BitYFlagTrialRate
public import BitYCertifiedPublic
public import BitYPreAuto

@[expose] public section

/-! The compiled source-residue branch switches on the modulus before
performing modular multiplication. Charge the exact emitted switch. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

def chooseMul (x : T) :=
  T.app (.app (.app BitYChoices.natCases x) intMulCode)
    (.lam (.app zmodMulCode (.app succCode (index 0))))

theorem pred {p : ℕ} (h : Within P ρ (num p) i) :
    Within (.app predCode P) ρ (num (p-1)) (i+15*p.size+6) := by
  obtain ⟨u,l,z⟩ := h
  obtain ⟨v,hv,a⟩ := BitYArithmetic.pred_counted z
  exact ⟨v,by omega,a⟩

theorem chosen (hp : 0<p) (x : Within P ρ (num p) i) :
    ∃ e,Within (chooseMul P) ρ
      (.pair zmodMulCode.right.right (.pair (num p) (.pair zmodMulCode.right e)))
      (i+30*p.size+100) := by
  let f := T.app zmodMulCode (.app succCode (index 0))
  let b := BitYChoices.natCases.right.right.right
  let c := T.pair (.lam b) (.pair (num p) (.pair BitYChoices.natCases.right ρ))
  let a := T.pair intMulCode.right ρ
  let e := T.pair (.pair f ρ) (.pair b (.pair a c))
  have w := idx 2 (num p) (env:=e) rfl
  have z := pred w
  have t := succ_apply (Within.arg (x:=num (p-1)) (f:=.pair f ρ))
  rw [Nat.sub_add_cancel hp] at t
  have l := Nat.size_le_size (Nat.sub_le p 1)
  refine ⟨.pair (num (p-1)) (.pair f ρ),?_⟩
  exact (Within.app (.app (.app .lam x .lam) .lam .lam) .lam
    (w.positive hp (Within.app .arg z (.app .lam t .lam)))).mono (by omega)

theorem selected {a b : ZMod p} (hp : 0<p) (x : Within P ρ (num p) i)
    (y : Within A ρ (residue p a) j) (z : Within B ρ (residue p b) k) :
    Within (.app (.app (chooseMul P) A) B) ρ (residue p (a*b))
      (i+j+k+30*p.size+residueBasicCost p.size+140) := by
  obtain ⟨_,u⟩ := chosen hp x
  exact (Within.app (.app u y .lam) z
    (mod_mul_body hp Within.outer.right.right.left Within.outer.left Within.arg)).mono (by omega)

theorem take_val {a : ZMod p} (hp : 0<p) (x : Within P ρ (num p) i)
    (y : Within A ρ (residue p a) j) :
    Within (.app (.app zmodValCode P) A) ρ (num a.val) (i+j+12) := by
  rw [residue_pos hp] at y
  exact (Within.app (.app .lam x .lam) y (Within.outer.left.positive hp .arg)).mono (by omega)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.selected
