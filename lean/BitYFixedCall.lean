module

public import BitYFixedCost
public import BitYProbeCountReady

@[expose] public section

/-! Account for the actual form installed by both numerical packet readers. -/
namespace BitYBaseCalls
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitOrderedBaseSeed (digits correction)
open BitYSetup.Field (baseForm)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 5800000

open BitYSetup (get)

theorem fixed (N n q r : ℕ) (γ η ν ρ : T) (i : Fin (n+2+1)) :
    Call (built n q r (BitYDigit.capture q r (n+2) N γ)
      (BitYCorrection.saved (request N n q r η) ν) ρ)
      (num i.val) (integer (baseForm N n q r i)) (fee N n q r+60) := by
  let u := BitYDigit.capture q r (n+2) N γ
  let v := BitYCorrection.saved (request N n q r η) ν
  let z := T.pair (num i.val) (built n q r u v ρ)
  apply Call.body
  have a := idx 4 (num q) (env:=z) rfl
  have b := idx 3 (num r) (env:=z) rfl
  have c := idx 2 u (env:=z) rfl
  have d := idx 1 v (env:=z) rfl
  have t : Within (.app (.lam .arg) (ix 0)) z (num i.val) 6 :=
    Within.app .lam (idx 0 (num i.val) (env:=z) rfl) Within.arg
  exact (Within.app (Within.app (Within.app (Within.app (Within.app .lam a .lam)
    b .lam) c .lam) d .lam) t (corrected N n q r γ η ν z i)).mono (by omega)

theorem init_realizes {N n : ℕ} {ρ x : T} (seed : Coefficients N n x)
    (hx : get ρ 1=x) (hn : get ρ 4=num n) :
    BitYSetup.Field.InitR n (baseForm N n) (.pair (.lam initBody) ρ) := by
  rintro q _ rfl
  refine ⟨_,(Call.body Within.lam).value,?_⟩
  rintro r _ rfl
  obtain ⟨m,γ,η,ν,⟨_,_,e,c⟩,d⟩ := init_counted seed hx hn q r
  cases e
  have h := BitYProbeCount.evaluation_unique c.value .lam
  subst m
  refine ⟨_,d.value,?_⟩
  rintro i _ rfl
  exact ⟨_,(fixed N n q r γ η ν (localEnv initBody ρ q r) i).value,rfl⟩

end
end BitYBaseCalls
#print axioms BitYBaseCalls.fixed
#print axioms BitYBaseCalls.init_realizes
