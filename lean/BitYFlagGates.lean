module

public import BitYFlagPaidLevels
public import BitYCertifiedPublic
public import BitYPreAuto

@[expose] public section

/-! Isolate the two emitted numerical gates. The option lookup selects
the empty GCD branch. Both the rejection path and the successful
continuation use the lexical capture produced by the compiler. -/
noncomputable section
namespace BitYFlagGates
open BitXCode BitYCost
open BitYSparseCode (push)
open BitYPrivate (RFactors)
open BitYFlagPaid (checks)
open BitPrivatePointInput (acceptTest)
set_option maxRecDepth 34000
set_option maxHeartbeats 3200000
set_option autoImplicit false
variable {fee N prime y Y a b i j n : ℕ} {x r s f g ρ z : T}

noncomputable def ratCode := YPrograms.code.BitAuxiliaryPaidPoint.afterRat
noncomputable def algCode := YPrograms.code.BitAuxiliaryPaidPoint.afterAlg
noncomputable def rational := (T.right^[11]) ratCode
noncomputable def algebraic := (T.right^[9]) algCode
noncomputable def rCase := rational.right.right
noncomputable def aCase := algebraic.right.right
noncomputable def rTest := rCase.right.right.right
noncomputable def aTest := aCase.right.right.right
noncomputable def rPass := rTest.right.right.right
noncomputable def aPass := aTest.right.right.right
noncomputable def rFail := rTest.right.right.left
noncomputable def aFail := aTest.right.right.left

noncomputable def captures : List T → T → T → T
  | [],_,ρ => ρ
  | v::vs,p,ρ => captures vs p.right (push v p.right ρ)

noncomputable def rat (fee N prime y Y a b : ℕ) (x r g f ρ : T) :=
  captures [num fee,num N,num prime,num y,num Y,num a,num b,x,r,g,f] ratCode ρ

noncomputable def alg (fee N prime Y b : ℕ) (x r s f ρ : T) :=
  captures [num fee,num N,num prime,num Y,num b,x,r,s,f] algCode ρ

def Lookup (N : ℕ) (r : T) := ∀ {A B env : T} {i j : ℕ},
  Within A env (num N) i → Within B env r j →
  Within (.app (.app YPrograms.code.BitPrivatePointInput.reportedFactor A) B)
    env .nil (i+j+100)

def Decision (N y a : ℕ) (r : T) (bit : Bool) := ∀ {A B D env : T} {i j k : ℕ},
  Within A env (num y) i → Within B env (num a) j → Within D env r.left k →
  Within (.app (.app (.app YPrograms.code.BitPrivatePointInput.acceptTest A) B) D)
    env (.bit bit) (i+j+k+checks N)

theorem decision {fs : SmallPart.Factors} {bit : Bool}
    (room : BitYSparse.FactorRoom (3*N.size+1) fs) (rep : RFactors fs r.left)
    (eq : acceptTest y a fs = bit) : Decision N y a r bit := by
  subst bit
  exact fun h u v=>BitYFlagAccept.measured room rep h u v

theorem rat_yes (lookup : Lookup N r) (test : Decision N y a r true)
    (w : Within rPass (push .nil rTest (rat fee N prime y Y a b x r g f ρ)) z i) :
    Within rCase (rat fee N prime y Y a b x r g f ρ) z (i+checks N+700) := by
  unfold Lookup at lookup
  unfold Decision at test
  have c := within_eval% rCase at (rat fee N prime y Y a b x r g f ρ) using [lookup,test,w]
  exact c.mono (by omega)

theorem alg_yes (lookup : Lookup N s) (test : Decision N Y b s true)
    (w : Within aPass (push .nil aTest (alg fee N prime Y b x r s f ρ)) z i) :
    Within aCase (alg fee N prime Y b x r s f ρ) z (i+checks N+700) := by
  unfold Lookup at lookup
  unfold Decision at test
  have c := within_eval% aCase at (alg fee N prime Y b x r s f ρ) using [lookup,test,w]
  exact c.mono (by omega)

theorem alg_no (lookup : Lookup N s) (test : Decision N Y b s false)
    (w : Within aFail (push .nil aTest (alg fee N prime Y b x r s f ρ)) z i) :
    Within aCase (alg fee N prime Y b x r s f ρ) z (i+checks N+700) := by
  unfold Lookup at lookup
  unfold Decision at test
  have c := within_eval% aCase at (alg fee N prime Y b x r s f ρ) using [lookup,test,w]
  exact c.mono (by omega)

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.alg_yes
