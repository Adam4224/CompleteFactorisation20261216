module

public import BitYFlagGateReports
public import BitYPublicSelectReady

@[expose] public section

/-! Close the trial hypothesis for every reached visit and every
supplied form closure with the stated lookup receipts. -/
namespace BitYFlagLaunch
open BitXCode BitYPublic
open BitYBackend (Cost Rate)
open BitYFlagPublic (Visit)
open Filter
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1700000
variable {k : ℕ} {X : ℕ→Type}

theorem installed_parts (late : 15≤k) (eq : Children.install)
    (v : ∀ N,X N→Visit k N) (g : ∀ N,X N→T) :
    ∃ L : Cost X, Rate 0 L ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
      PartsReports (v N x) (g N x) (L N x) := by
  have h := Children.prep_rate (extent_rate (reportSpan_rate late X))
  apply paid_reports late v g h
  refine Eventually.of_forall ?_
  intro N _ p same _ hb vec room s y good rep
  subst N
  exact Children.ready eq room hb good rep

theorem installed_trials (late : 15≤k) (eq : Children.install)
    (v : ∀ N,X N→Visit k N) (g : ∀ N,X N→T) :
    ∃ o : Cost X, Rate 0 o ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,BitYFlagTrial.ReachedRequired
      YPrograms.code.BitAuxiliaryPaidTrial.trial (v N x) (g N x) (o N x) :=
  parts_reached late v g (installed_parts late eq v g)

end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.installed_trials
