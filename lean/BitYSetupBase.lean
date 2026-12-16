module

public import BitYCertifiedSetup
public import BitYSetupPacket

@[expose] public section

/-! The two base applications passed to each numerical packet.
Expose both stored coefficient callbacks in the resulting closure. -/
namespace BitYBaseCalls
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitYSetup (get)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 5600000

noncomputable def seedPart := T.app (.lam (.fst (.snd (.snd (.snd (.snd (ix 0))))))) (ix 3)
noncomputable def partialCall (proj : T) :=
  T.app (.app (.app (.lam proj) seedPart) (ix 1)) (ix 0)
noncomputable def initBody :=
  T.app (.app (.app (.app (.app YPrograms.code.FifthSourcePairCase.fixed (ix 6))
    (ix 1)) (ix 0)) (partialCall (.fst (ix 0)))) (partialCall (.fst (.snd (ix 0))))
noncomputable def actualBase (p : T) := p.right.right.right.right.right.right.right.right.left.right.right

theorem installed_base :
    actualBase YPrograms.code.BitNumericalSetupCursor.main = .lam (.lam initBody) ∧
    actualBase YPrograms.code.BitNumericalSetupCursor.auxiliary = .lam (.lam initBody) :=
  ⟨rfl,rfl⟩

noncomputable def fixedBody := YPrograms.code.FifthSourcePairCase.fixed.right.right.right.right.right.right
noncomputable def built (n q r : ℕ) (u v ρ : T) :=
  T.pair fixedBody (put [num n,num q,num r,u,v] YPrograms.code.FifthSourcePairCase.fixed ρ)
noncomputable def initCost (N n q r : ℕ) := setup n+price N n q r+150

theorem init_counted {N n : ℕ} {ρ x : T} (seed : Coefficients N n x)
    (hx : get ρ 1=x) (hn : get ρ 4=num n) (q r : ℕ) :
    ∃ m γ η ν, Call (.pair (.lam initBody) ρ) (num q) m 1 ∧
      Call m (num r) (built n q r (BitYDigit.capture q r (n+2) N γ)
        (BitYCorrection.saved (request N n q r η) ν) (localEnv initBody ρ q r)) (initCost N n q r) := by
  let z := localEnv initBody ρ q r
  have a := idx 3 x (env:=z) hx
  have b := idx 6 (num n) (env:=z) hn
  have d := idx 1 (num q) (env:=z) rfl
  have t := idx 0 (num r) (env:=z) rfl
  let u := x.right.right.right.right.left
  have val : Within seedPart z u 17 :=
    (Within.app .lam a Within.arg.snd.snd.snd.snd.fst).mono (by omega)
  have c := Within.app .lam val Within.arg.fst
  have e := Within.app .lam val Within.arg.snd.fst
  obtain ⟨γ,i⟩ := digits_counted seed.1 c d t
  obtain ⟨η,ν,j⟩ := correction_counted seed.2 e d t
  refine ⟨T.pair initBody (.pair (num q) (.pair (.lam initBody) ρ)),γ,η,ν,Call.body Within.lam,?_⟩
  apply Call.body
  refine BitYCost.Within.mono (Within.app (Within.app (Within.app (Within.app
    (Within.app .lam b .lam) d .lam) t .lam) i .lam) j .lam) ?_
  unfold initCost
  omega

end
end BitYBaseCalls
#print axioms BitYBaseCalls.installed_base
#print axioms BitYBaseCalls.init_counted
