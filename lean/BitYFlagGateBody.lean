module

public import BitYFlagGates
public import BitYPublicRankInput

@[expose] public section

/-! Lift each reached guard through its emitted numerical surcharge.
The successful branch and rejection branch use the same captured values. -/
noncomputable section
namespace BitYFlagGates
open BitXCode BitYCost BitYPublic
open BitXCode (index)
open BitYSparseCode (push idx)
open BitYPublic.Transaction (Bound Request bonus_run recover)
open BitYPrivate (RFactors)
open BitYFlagPaid (checks)
open BitPrivatePointInput (acceptTest)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedGateWiring (Report)
open BitAuxiliaryPaidDrive (Pay billedCandidate)
set_option maxRecDepth 34000
set_option maxHeartbeats 3900000
set_option autoImplicit false
variable {fee N prime y Y a b i j n L H M : ℕ} {x r s f g ρ z : T} {bits tail : List Bool}
variable {ans : ℕ × Option (Result N Unit × List Bool)}


def overhead (N fee M : ℕ) := checks N + 15*fee.size + 64*M + 1300

theorem pass_rat (lookup : Lookup N r) (test : Decision N y a r true)
    (width : ans.1.size≤M)
    (next : Bound rPass (push .nil rTest (rat fee N prime y Y a b x r g f ρ)) bits ans L) :
    Bound rational (rat fee N prime y Y a b x r g f ρ) bits (fee+ans.1,ans.2)
      (L+overhead N fee M) := by
  let e := rat fee N prime y Y a b x r g f ρ
  have inner : Bound rCase e bits ans (L+checks N+700) := by
    obtain ⟨_,_,_,_,w,c,h,u⟩ := next
    exact ⟨_,_,_,_,rat_yes lookup test w,c,h,by omega⟩
  exact (bonus_run (idx 10 (num fee) (env:=e) rfl) inner).mono (by unfold overhead; omega)

theorem pass_alg (lookup : Lookup N s) (test : Decision N Y b s true)
    (width : ans.1.size≤M)
    (next : Bound aPass (push .nil aTest (alg fee N prime Y b x r s f ρ)) bits ans L) :
    Bound algebraic (alg fee N prime Y b x r s f ρ) bits (fee+ans.1,ans.2)
      (L+overhead N fee M) := by
  let e := alg fee N prime Y b x r s f ρ
  have inner : Bound aCase e bits ans (L+checks N+700) := by
    obtain ⟨_,_,_,_,w,c,h,u⟩ := next
    exact ⟨_,_,_,_,alg_yes lookup test w,c,h,by omega⟩
  exact (bonus_run (idx 8 (num fee) (env:=e) rfl) inner).mono (by unfold overhead; omega)

def refused (N : ℕ) : Result N Unit := ⟨⟨none,true,false,false⟩,(),.failed⟩

theorem decline_alg (lookup : Lookup N s) (test : Decision N Y b s false)
    (fee prime : ℕ) (x r f ρ : T) (bits : List Bool) :
    Bound algebraic (alg fee N prime Y b x r s f ρ) bits (fee+0,some (refused N,bits))
      (overhead N fee 0) := by
  let e := alg fee N prime Y b x r s f ρ
  let env := push .nil aTest e
  have total := within_eval% (T.app aFail (.literal (.bits bits))) at env using []
  let reject : T := .pair (.pair .nil (.pair (.bit true) (.pair .nil (.pair .nil .nil))))
    (.pair .nil (.pair (.pair (.tag 0) .nil) .nil))
  have total' : Within (.app aFail (.literal (.bits bits))) env
      (.pair (num 0) (.pair (.pair reject (.bits bits)) .nil)) 300 := total.mono (by omega)
  obtain ⟨_,_,_,w,h,l⟩ := recover total'
  have inner : Bound aCase e bits (0,some (refused N,bits)) (300+checks N+700) :=
    ⟨_,_,_,_,alg_no lookup test w,h,⟨_,rfl,_,_,rfl,
      ⟨⟨rfl,rfl,rfl,rfl,trivial⟩,rfl,⟨rfl,trivial⟩,trivial⟩,bool_bits bits⟩,by omega⟩
  exact (bonus_run (idx 8 (num fee) (env:=e) rfl) inner).mono (by
    simp only [overhead,Nat.size_zero]
    omega)

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.decline_alg
