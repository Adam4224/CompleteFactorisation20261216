module

public import BitYExecutePass
public import BitYCallbackHeader

@[expose] public section

/-! Success of the phase requires pricing only the private callback
after a successful probe. All the other branches are covered here. -/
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

noncomputable def probes (N : ℕ) := ⌊Real.exp ((1/2)*H N)⌋₊
noncomputable def setup (N : ℕ) :=
  probes N + (N.size+2)^BitYSeed.exp BitYSetup.sizeFast + 4500

variable {k : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

def Bound (k N : ℕ) : Prop :=
  ∀ [NeZero N] (n m : ℕ), n+2=FifthWindowCase.mainDegree N →
    m+2=LateAuxiliarySchedule.fieldDegree k N →
    ∀ {w : List Bool} {ρ x y : T} (P : Pass k N n m w ρ x y)
      (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (B : ℕ),
    P.Paid rh grh B → Visits hook (cap hook P.r (.bits P.t) ρ) (setup N+B)

theorem bound (late : 15 ≤ k) : ∀ᶠ N : ℕ in atTop, Bound k N := by
  filter_upwards [BitYSetup.reached_rate late] with N run
  intro inst n m dn dm w ρ x y P rh grh B pay
  let γ := P.capture
  let E := chargedEnv k N n m x y P.r P.t γ
  obtain ⟨v,z,run,rel,installed,le⟩ := run n m dn dm (P.D rh grh) P.p (P.cert rh grh).size
    (P.same rh grh) (NativeLiteralPrimeTest.correct rh grh) P.t P.r E P.produced
  obtain ⟨_,h⟩ := BitYSetup.visits (layout k N n m x y P.r P.t γ) pay run rel installed
  obtain ⟨y,t⟩ := charge P.loaded P.built h
  have l : z ≤ probes N := Nat.le_floor le
  exact ⟨y,t.mono (by unfold setup; omega)⟩

noncomputable def fee (k N : ℕ) :=
  BitYReaders.total k N (mainDegree N-2) (auxiliaryDegree k N-2)+setup N+1800

variable {D : ℕ → ℕ} {N : ℕ}

def OnPath (z : History k rh grh D N) (B : ℕ) : Prop :=
  ∀ (ρ x y : T),
    Eval (fstSeed c e) (env c e program k N z.suffix ρ) x →
    Eval (sndSeed c e) (push x (second c e program) (env c e program k N z.suffix ρ)) y →
    ∀ [NeZero N] (P : Pass k N (mainDegree N-2) (auxiliaryDegree k N-2)
       z.suffix (loaded k N z.suffix ρ x y) x y),
    P.Paid rh grh B

end
end BitYExecute
#print axioms BitYExecute.bound
