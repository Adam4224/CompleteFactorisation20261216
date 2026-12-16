module

public import BitYFlagSupport
public import BitYFlagHead

@[expose] public section

/-! A uniform, subexponential bound for all physical calls on the
resident public family. The exponent is fixed independently of N. -/
namespace BitYFlagPhysical
open BitXCode BitYCost
open BitYFeasible (Small)
open BitYProbeCount (access RNumbers)
open BitYFamily (Lookups)
open BitYFlag (headCost Fits)
open BitYSetup.Field (formBits)
open BitYSetup.Field.Guard (read)
open BitYSeed (natural mainScaleCost auxScaleCost mainSize auxSize)
open BitSeedSelection.IntegerSchedule (mainHeight auxiliaryHeight mainHeight_eq auxiliaryHeight_eq)
open BitNumericalSetupCursor (mainScale auxScale mainScale_eq auxScale_eq)
open BitYBackend (Rate Cost)
open BitYFlagPublic (Visit)
open Filter
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers numbers_exact)
open LateUniformProbeFamily (width)
open LateOpenedFamilyBudget (levels)
open FifthIncoming (fieldPrimes offsets)
open FiniteGaussianCost (radius)
open FifthWindowCase (mainDegree)
open LateAuxiliarySchedule (fieldDegree)
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
noncomputable section
variable {k N n m : ℕ} {X : ℕ→Type}

def drawPrice (k N : ℕ) :=
  (N.size+N.size+heights k N+heights k N+2)^Classical.choose head_power

def limit (k N : ℕ) :=
  access N.size+500 + drawPrice k N + access (N.size^8) + heights k N + N.size + span k N

def price (k N n m : ℕ) := limit k N + metadata N n m+15

theorem access_small {f : ℕ→ℕ} (h : Small Nat.size f) :
    Small Nat.size (fun N=>access (f N)) :=
  h.mul (((Small.const 15).mul h.bits).add (Small.const 30))

theorem limit_small (k : ℕ) : Small Nat.size (limit k) := by
  have n := Small.scale (w:=Nat.size)
  have h := heights_small k
  have d := ((((n.add n).add h).add h).add (Small.const 2)).pow (Classical.choose head_power)
  exact ((((((access_small n).add (Small.const 500)).add d).add
    (access_small (n.pow 8))).add h).add n).add (span_small k)

theorem price_rate (late : 15≤k) (v : ∀ N,X N→Visit k N) :
    Rate 0 (fun N x=>price k N (v N x).n (v N x).m) := by
  obtain ⟨p,h⟩ := limit_small k
  have z : Rate (X:=X) 0 (fun N _=>limit k N) :=
    ((Rate.bits.add (Rate.c 2)).pow p).mono (Eventually.of_forall fun _ _=>h _)
  exact (z.add (metadata_rate late v)).add (Rate.c 15)

theorem enough (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N] (n m : ℕ),n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m), Fits D (access N.size+500) (price k N n m) ∧
      access N.size+15≤price k N n m ∧ metadata N n m+15≤price k N n m := by
  filter_upwards [BitYSparse.geometry_data late] with N e
  intro inst n m dn dm D
  refine ⟨?_,by unfold price limit; omega,by unfold price; omega⟩
  intro j
  obtain ⟨dh,cf⟩ := e _ _ dn dm D j
  have cap : NativeProbeIdealField.count (D.P j) ≤ N.size^8 :=
    PhysicalProbeSourceLaw.singleCap (D.P j) D.large dh cf
  have acc : access (NativeProbeIdealField.count (D.P j)) ≤ access (N.size^8) :=
    Nat.mul_le_mul cap (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size cap)) _)
  obtain ⟨a,b,len,w⟩ := values D j
  have c : headCost N (levels n m j) (D.P j).Q (D.P j).r ≤ drawPrice k N :=
    (Classical.choose_spec head_power _ _ _ _).trans (Nat.pow_le_pow_left (by omega) _)
  dsimp only
  unfold price limit
  refine ⟨by omega,by omega,by omega,by omega,by omega,fun i=>?_⟩
  exact (w i).trans (by omega)

end
end BitYFlagPhysical
set_option linter.hashCommand false in
#print axioms BitYFlagPhysical.enough
