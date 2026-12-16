module

public import BitYExecuteBound

@[expose] public section

/-! Move the cost boundary to the captured continuation on a successful
probe. In particular no setup, assembly, or seed prices remain open. -/
namespace BitYExecute
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitYReaders (Reads Reply Tags somePair)
open BitXCode (index)
open BitYBaseCalls (Coefficients)
open BitYArithmetic (primeCode)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 10500000
open BitYSetup (get Produced RSeed)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open RoughFieldProbeComposition (Records)
open NativeLiteralPrimeTest (test)
open BitYVisits (unique reached)
open BitPublicAttempt (Ready)
open BitDenseSeededWatchdog (Runtime)
open ReachedVerifiedFactorOutput (Factor)
open LateOpenedProbePayoff (Data)
open BitIntegerProbeCursor (recordForm)
open RoughSourcedProbeCursor (initial)
open BitYSetup (Continue)
open BitYBaseCalls (c e)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree mainDegree_eq auxiliaryDegree_eq)
open BitYDispatch (History)
open Filter IntegerInputScales

open BitYBackend (Cost Rate)

variable {k : ℕ} {D : ℕ → ℕ} {N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {B : ℕ} {z : History k rh grh D N}

theorem finish (h : Bound k N) (paid : OnPath z B) :
    ∃ v, ∀ ρ x y,
    let a := env c e program k N z.suffix ρ
    let b := push x (second c e program) a
    Eval (fstSeed c e) a x → Eval (sndSeed c e) b y →
    Coefficients N (mainDegree N-2) x → Coefficients N (auxiliaryDegree k N-2) y →
    Within program (push y program b) v (fee k N+B) := by
  have ready := BitPublicAttempt.guard_iff.mp z.yes
  let _ := ready.neZero
  refine ⟨BitYPhase.receipt (BitXUncut.afterReached ready rh grh z.pos z.suffix),?_⟩
  intro ρ x y a b l r hx hy
  refine fix_result ready rh grh z.pos z.suffix l r ?_
  have left := congrArg (fun i : ℕ => i-2) (mainDegree_eq z.pos)
  have right := congrArg (fun i : ℕ => i-2) (auxiliaryDegree_eq (k:=k) z.pos)
  obtain ⟨S,sx⟩ := main_seed ready left rfl rfl l
  obtain ⟨U,sy⟩ := aux_seed ready right rfl rfl r
  have src := actual_input k N z.suffix ρ x y
  let g := loaded k N z.suffix ρ x y
  have layout : Loaded k N (mainDegree N-2) (auxiliaryDegree k N-2) x y g :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have m : (mainDegree N-2)+2 = FifthWindowCase.mainDegree N :=
    (congrArg (fun i => i+2) left).trans (BitPublicAttempt.mainDegree_exact N)
  have d : (auxiliaryDegree k N-2)+2 = LateAuxiliarySchedule.fieldDegree k N :=
    (congrArg (fun i => i+2) right).trans (BitPublicAttempt.auxiliaryDegree_exact k N)
  have run : Visits program g (BitYReaders.total k N (mainDegree N-2) (auxiliaryDegree k N-2)
      +220+(setup N+B)+1500) := by
    refine control (read src hx hy) ?_
    intro q t row
    obtain ⟨p,ok,receipt⟩ := seen src sx sy row.value
    obtain ⟨u,built⟩ := data_cost (cap hook q.left (.bits t) g)
    let P : Pass k N (mainDegree N-2) (auxiliaryDegree k N-2) z.suffix g x y :=
      ⟨ready,z.pos,layout,S,U,sx,sy,hx,hy,p,t,ok,q.left,receipt,u,built⟩
    exact h _ _ m d P rh grh B (paid ρ x y l r P)
  obtain ⟨_,v⟩ := run
  exact ⟨_,v.mono (by unfold fee; omega)⟩

theorem prepared (late : 15 ≤ k) {f : Cost (History k rh grh D)}
    (pay : ∀ᶠ N : ℕ in atTop, ∀ z : History k rh grh D N, OnPath z (f N z)) :
    BitYBaseCalls.Prepared BitYReduced.dispatch (fun N z => fee k N+f N z) := by
  rw [identical]
  filter_upwards [bound late,pay] with N h p
  exact fun z => finish h (p z)

end
end BitYExecute
#print axioms BitYExecute.prepared
