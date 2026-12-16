module

public import BitYPublicPlanCompile
public import BitYPublicBuild

@[expose] public section

/-! Closed k-only compilation shared by raw quota and schedule.
The closure and its fee are independent of the modulus and the caller. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost BitYFeasible
open BitYSeed (Bounded)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree auxiliaryHeight)
open BitAuxiliaryNumberSchedule (Schedule Frame Row)
open BitYProbeCount (frame lambdas)
open BitYPre (indexed)
open BitXCode (index)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
namespace Plan

theorem template : ∃ f : T, ∀ k, ∃ i, Call f (num k) (planTree (prepare k)) i := by
  obtain ⟨v,_,h⟩ := YPrograms.correct.BitYPublic.Plan.prepare .nil
  refine ⟨v,fun k => ?_⟩
  obtain ⟨y,e,r⟩ := h k _ rfl
  rw [unique (p:=prepare k) r] at e
  exact app_call e

def closure := Classical.choose template
def fee (k : ℕ) := Classical.choose (Classical.choose_spec template k)
theorem get (k : ℕ) : Call closure (num k) (planTree (prepare k)) (fee k) :=
  Classical.choose_spec (Classical.choose_spec template k)

def body (p : T) := T.app (.lam p) (.app (.literal closure) (index 1))
def code (p : T) := lambdas 2 (body p)
def quota := term (index 2) (index 1) (.fst .arg)
def mountCost (k N : ℕ) := fee k+scheduleCost k N (prepare k)+12
def rawCost (k N : ℕ) := fee k+price k N (prepare k).1+30

variable {k N : ℕ} {a b ρ : T} {i j : ℕ}

theorem raw_body (k N : ℕ) (ρ : T) :
    Within (body quota) (frame (num N) (body quota) (frame (num k) (.lam (body quota)) ρ))
      (num (BitPrivateInitializedSlot.raw k N)) (rawCost k N - 4) := by
  let e := frame (num N) (body quota) (frame (num k) (.lam (body quota)) ρ)
  have c := (get k).run (Within.literal (ρ:=e)) (indexed 1 rfl)
  let env := frame (planTree (prepare k)) quota e
  have t : Within .arg env (planTree (prepare k)) 2 := .arg
  have r := run (indexed 2 (x:=num k) (ρ:=env) rfl)
    (indexed 1 (x:=num N) rfl) t.left
  rw [raw_ok] at r
  exact (Within.app .lam c r).mono (by unfold rawCost; omega)

theorem mount_body (k N : ℕ) (ρ : T) :
    ∃ y, Within (body schedule)
      (frame (num N) (body schedule) (frame (num k) (.lam (body schedule)) ρ))
      y (mountCost k N - 4) ∧ RSchedule (BitAuxiliaryNumberSchedule.mount k N) y := by
  let e := frame (num N) (body schedule) (frame (num k) (.lam (body schedule)) ρ)
  have c := (get k).run (Within.literal (ρ:=e)) (indexed 1 rfl)
  let env := frame (planTree (prepare k)) schedule e
  have t : Within .arg env (planTree (prepare k)) 2 := .arg
  obtain ⟨y,h,r⟩ := schedule_run (k:=k) (N:=N) (indexed 2 rfl) (indexed 1 rfl) t
  rw [build_ok] at r
  exact ⟨_,(Within.app .lam c h).mono (by unfold mountCost; omega),r⟩

theorem raw_run (hk : Within a ρ (num k) i) (hn : Within b ρ (num N) j) :
    Within (.app (.app (code quota) a) b) ρ (num (BitPrivateInitializedSlot.raw k N))
      (i+j+rawCost k N) :=
  (Within.app (Within.app .lam hk .lam) hn (raw_body k N ρ)).mono (by unfold rawCost; omega)

theorem mount_run (hk : Within a ρ (num k) i) (hn : Within b ρ (num N) j) :
    ∃ y, Within (.app (.app (code schedule) a) b) ρ y
      (i+j+mountCost k N) ∧ RSchedule (BitAuxiliaryNumberSchedule.mount k N) y := by
  obtain ⟨y,h,r⟩ := mount_body k N ρ
  exact ⟨_,(Within.app (Within.app .lam hk .lam) hn h).mono (by unfold mountCost; omega),r⟩

end Plan
end BitYPublic

open BitXCode BitYPublic
def YPrograms.code.BitAuxiliaryNumberSchedule.mount := Plan.code Plan.schedule
def YPrograms.code.BitPrivateInitializedSlot.raw := Plan.code Plan.quota

theorem YPrograms.correct.BitAuxiliaryNumberSchedule.mount (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => RSchedule) BitAuxiliaryNumberSchedule.mount
      YPrograms.code.BitAuxiliaryNumberSchedule.mount ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  obtain ⟨_,h,r⟩ := Plan.mount_body k N ρ
  exact ⟨_,h.value,r⟩

theorem YPrograms.correct.BitPrivateInitializedSlot.raw (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => RN) BitPrivateInitializedSlot.raw
      YPrograms.code.BitPrivateInitializedSlot.raw ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  exact ⟨_,(Plan.raw_body k N ρ).value,rfl⟩

#print axioms YPrograms.correct.BitAuxiliaryNumberSchedule.mount
#print axioms YPrograms.correct.BitPrivateInitializedSlot.raw
