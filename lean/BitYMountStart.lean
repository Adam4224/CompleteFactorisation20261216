module

public import BitYNumberPrice
public import BitYSourceBody
public import BitYScreenInitial

@[expose] public section

noncomputable section
namespace BitYMount
open BitXCode BitYCost BitYPrivate BitYScreen
open BitXCode (index)
open BitYPre (indexed)
open BitReachedDescentCharge (perLaunchBudget)
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
variable {k N n Q r d L : ℕ} {ρ η x y z t u v g l h f b core : T}

open BitYNumber (topCode scheduleCode topTree schedTree top_body schedule_body openFee)

noncomputable def term (core : T) :=
  (((((((((((lamN 13 core).app T.nil.literal).app T.nil.literal).app (index 15)).app (index 4)).app
    (index 3)).app ((topCode.app (index 16)).app (index 15))).app
    ((scheduleCode.app (index 16)).app (index 15))).app (index 14)).app (index 2)).app (index 1)).app (index 0)
noncomputable def descend (core : T) (k N Q r n : ℕ) (f t b ρ : T) :=
  T.pair core.lam (frameN (lamN 2 core)
    [.nil,.nil,num N,num Q,num r,topTree k N,schedTree k N,num n,f,t,b] ρ)

theorem descending (core : T)
    (kn : Within (index 16) ρ (num k) 34) (nn : Within (index 15) ρ (num N) 32)
    (dn : Within (index 14) ρ (num n) 30)
    (point : Within (index 4) ρ (num Q) 10) (off : Within (index 3) ρ (num r) 8)
    (form : Within (index 2) ρ f 6) (tape : Within (index 1) ρ t 4) (bad : Within (index 0) ρ b 2) :
    Within (term core) ρ (descend core k N Q r n f t b ρ) (openFee k N+400) := by
  have top := Within.app (.app .lam kn .lam) nn (top_body k N ρ)
  have schedule := Within.app (.app .lam kn .lam) nn (schedule_body k N ρ)
  exact (Within.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .lam .literal .lam)
    .literal .lam) nn .lam) point .lam) off .lam) top .lam) schedule .lam)
    dn .lam) form .lam) tape .lam) bad .lam).mono (by omega)

noncomputable def readyCode :=
  ((((BitYSource.code.app (index 16)).app T.nil.literal).app (index 5)).app (index 4)).app (index 0)
noncomputable def gateCode := (((countedGateCode.app T.nil.literal).app T.nil.literal).app (index 17)).app (index 16)
noncomputable def activated :=
  ((((YPrograms.code.BitPrivateSlotInput.slotInput.app (index 16)).app T.nil.literal).app
    (index 6)).app gateCode).app readyCode

noncomputable def slot (p : Plan) (g l ρ : T) :=
  T.pair (lamN 2 slotBody) (frameN (lamN 3 slotBody) [num p.N,.nil,p.cap,g,l] ρ)

theorem activate (p : Plan)
    (kn : Within (index 17) ρ (num p.k) 36) (nn : Within (index 16) ρ (num p.N) 34)
    (policy : Within (index 6) ρ p.cap 14) (point : Within (index 5) ρ (num Q) 12)
    (off : Within (index 4) ρ (num r) 10) (sel : Within (index 0) ρ x 2) :
    Within activated ρ (slot p (gateFn p.k p.N ρ) (BitYSource.closure p.N Q r .nil x ρ) ρ) 300 := by
  have src : Within readyCode ρ (BitYSource.closure p.N Q r .nil x ρ) 74 :=
    (Within.app (.app (.app (.app (.app .lam nn .lam) .literal .lam) point .lam) off .lam) sel .lam).mono
      (by decide)
  have paid : Within gateCode ρ (gateFn p.k p.N ρ) 90 :=
    (Within.app (.app (.app (.app .lam .literal .lam) .literal .lam) kn .lam) nn .lam).mono (by decide)
  exact (Within.app (.app (.app (.app (.app .lam nn .lam) .literal .lam) policy .lam) paid .lam)
    src .lam).mono (by decide)
end BitYMount
#print axioms BitYMount.descending
#print axioms BitYMount.activate
