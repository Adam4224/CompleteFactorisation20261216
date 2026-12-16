module

public import BitYFlagSlot
public import BitYFlagTotal
public import BitYSetupTables

@[expose] public section

/-! The actual installed table and the two lookup wrappers. All estimates
are uniform in the reached records. -/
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

def metadata (N n m : ℕ) := BitYSetup.cost N n m N.size (250*(N.size+1)^2)
def auxPrice (N n m : ℕ) := metadata N n m + 38*N.size+500+250*(N.size+1)^2
def validPrice (N n m : ℕ) := metadata N n m + (N.size^3+1) + N.size^8

theorem metadata_rate (late : 15≤k) (v : ∀ N,X N→Visit k N) :
    Rate 0 (fun N x=>metadata N (v N x).n (v N x).m) := by
  obtain ⟨D,j,h⟩ := BitYSetup.cost_poly 250 2
  refine ((Rate.c D).left ((Rate.bits.add (Rate.c 1)).pow j)).mono ?_
  filter_upwards [BitYFlagPublic.degrees late] with N e
  intro x
  obtain ⟨n,m⟩ := e _ _ (v N x).dn (v N x).dm
  exact h N _ _ n m

theorem auxPrice_rate (late : 15≤k) (v : ∀ N,X N→Visit k N) :
    Rate 0 (fun N x=>auxPrice N (v N x).n (v N x).m) :=
  (((metadata_rate late v).add ((Rate.c 38).left Rate.bits)).add (Rate.c 500)).add
    ((Rate.c 250).left ((Rate.bits.add (Rate.c 1)).pow 2))

theorem validPrice_rate (late : 15≤k) (v : ∀ N,X N→Visit k N) :
    Rate 0 (fun N x=>validPrice N (v N x).n (v N x).m) :=
  ((metadata_rate late v).add ((Rate.bits.pow 3).add (Rate.c 1))).add (Rate.bits.pow 8)

theorem valid (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N] (n m : ℕ),n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (a : FieldSlot N.size→ProbeNumbers),
    (∀ i,a i=numbers (D.P i) (width N)) →
    ∀ {b : T},Lookups (fun _=>RNumbers) (metadata N n m) a b →
      BitYFlagMark.Valid a b (validPrice N n m) := by
  filter_upwards [BitYSparse.geometry_data late] with N e
  intro inst n m dn dm D a known b h
  constructor
  · intro i
    obtain ⟨v,c,r⟩ := h i
    exact ⟨v,c.mono (by unfold validPrice; omega),r⟩
  intro i
  obtain ⟨dh,coeff⟩ := e n m dn dm D i
  have d : levels n m i+2≤N.size := by omega
  have bad : (a i).bad.natAbs.size ≤ N.size^3+1 := by
    rw [known i,(numbers_exact (D.P i) _).1]
    have q := Nat.size_le_size (NativeProbeDeterminantHeight.native_D_size (D.P i) D.large d coeff)
    rw [Nat.size_pow] at q
    exact q
  have cnt : (a i).count≤N.size^8 := by
    rw [BitYFlag.index_size D a known i]
    exact PhysicalProbeSourceLaw.singleCap (D.P i) D.large dh coeff
  have sz := (BitYSparse.self_size _).trans cnt
  unfold validPrice
  omega

end
end BitYFlagPhysical
set_option linter.hashCommand false in
#print axioms BitYFlagPhysical.valid
