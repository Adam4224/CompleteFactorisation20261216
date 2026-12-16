module

public import BitYFlagGateBody

@[expose] public section

/-! Captures of both continuations in the emitted public transaction.
Only the free values read by these closures are identified here. -/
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


noncomputable def pointCode := YPrograms.code.BitAuxiliaryPaidPoint.point
noncomputable def bindCode := ((T.right^[11]) pointCode).right.right.right.right.right
noncomputable def rCall := bindCode.right.right.right
noncomputable def aCall := rPass.right.right.right

noncomputable def outer (fee N prime y Y a b : ℕ) (x u g f ρ : T) :=
  captures [num fee,num N,num prime,num y,num Y,num a,num b,x,u,g,f] pointCode ρ

noncomputable def ratInput (fee N prime y Y a b : ℕ) (x r u g f ρ : T) :=
  push r rCall (outer fee N prime y Y a b x u g f ρ)

noncomputable def ratOpen (fee N prime y Y a b : ℕ) (x r u g f ρ : T) :=
  rat fee N prime y Y a b x r g f (ratInput fee N prime y Y a b x r u g f ρ)

noncomputable def inside (fee N prime y Y a b : ℕ) (x r u g f ρ : T) :=
  push .nil rTest (ratOpen fee N prime y Y a b x r u g f ρ)

noncomputable def algInput (fee N prime y Y a b : ℕ) (x r s u g f ρ : T) :=
  push s aCall (inside fee N prime y Y a b x r u g f ρ)

noncomputable def algOpen (fee N prime y Y a b : ℕ) (x r s u g f ρ : T) :=
  alg fee N prime Y b x r s f (algInput fee N prime y Y a b x r s u g f ρ)

variable {u : T}

theorem call_rat
    (h : Bound rational (ratOpen fee N prime y Y a b x r u g f ρ) bits ans L) :
    Bound rCall (ratInput fee N prime y Y a b x r u g f ρ) bits ans (L+250) := by
  obtain ⟨_,_,_,_,w,c,q,p⟩ := h
  have e := within_eval% rCall at (ratInput fee N prime y Y a b x r u g f ρ) using [w]
  exact ⟨_,_,_,_,e,c,q,by omega⟩

theorem call_alg
    (h : Bound algebraic (algOpen fee N prime y Y a b x r s u g f ρ) bits ans L) :
    Bound aCall (algInput fee N prime y Y a b x r s u g f ρ) bits ans (L+250) := by
  obtain ⟨_,_,_,_,w,c,q,p⟩ := h
  have e := within_eval% aCall at (algInput fee N prime y Y a b x r s u g f ρ) using [w]
  exact ⟨_,_,_,_,e,c,q,by omega⟩

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.call_alg
