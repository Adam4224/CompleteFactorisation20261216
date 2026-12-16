module

public import BitYPublicFields
public import BitYPublicPreparation

@[expose] public section

/-! Charged composite from the curried field-call closure through the
queue. The high-level expression is precisely the body of the pivot. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)


namespace Pivot
open LateAuxiliaryOrderedPivot (Draw)
open BitPublicPaidPivot (fields)

def body (run a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : T) : T :=
  (.app (.app (.app (.app (.app (.app Queue.code a3) a11) a2) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (Fields.code run) a0) a1) a2) a2) a3) a4) a5) a6) a7) a8)) a9) a10)

def price (s n fee K U count : ℕ) :=
  Queue.bill fee (1 + Fields.bill s n fee K U) (s*(fee+U)) count + 21

theorem counted {run t v F B w ρ : T} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {fee N n K U : ℕ} {S : Schedule} {xs : List Draw} {ps : List ℕ} {bits : List Bool}
    {forms : Fin xs.length → FieldIncidences.Form (n+2)} {bad : Fin xs.length → ℤ}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : T} {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 : ℕ}
    (calls : ∀ p ∈ ps, Fields.Calls True run rh grh fee fee N S t xs forms F bad B p K U)
    (hx : RL Fields.RDraw xs v) (hp : RL RN ps w)
    (h0 : Within a0 ρ .nil i0)
    (h1 : Within a1 ρ .nil i1)
    (h2 : Within a2 ρ (num fee) i2)
    (h3 : Within a3 ρ (num N) i3)
    (h4 : Within a4 ρ t i4)
    (h5 : Within a5 ρ v i5)
    (h6 : Within a6 ρ (num n) i6)
    (h7 : Within a7 ρ F i7)
    (h8 : Within a8 ρ B i8)
    (h9 : Within a9 ρ w i9)
    (h10 : Within a10 ρ (.bits bits) i10)
    (h11 : Within a11 ρ (num xs.length) i11) :
    ∃ y, Within (body run a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ y
      (i0+i1+i2+i3+i4+i5+i6+i7+i8+i9+i10+i11+2*i2+i3+price xs.length n fee K U ps.length) ∧
      ROutcome N (REntries xs.length) (queue fee (fields rh grh fee fee N S xs forms bad) ps bits) y := by
  have mount := Fields.mount (run:=run) h0 h1 h2 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨y,e,h⟩ := Queue.counted (Fields.primes hx ρ calls) hp h3 h11 h2 mount h9 h10
  exact ⟨y,e.mono (by unfold price; omega),h⟩

end Pivot
end BitYPublic
#print axioms BitYPublic.Pivot.counted
