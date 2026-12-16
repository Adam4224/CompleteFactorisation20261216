module

public import LateInternalPhysicalExchangeLaw
public import LateInternalOriginalDebit

@[expose] public section

/-! Astra 6.2. The actual exchanged incidence on each incoming prime
is paid at its child field's original marked measure. -/
noncomputable section
namespace LateInternalPhysicalExchangePrice

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainIncoming NativeLateMainSchedule NativeLateMainRootTape
open LateInternalGeometry FifthIncomingPublic
open LateInternalPhysicalIncidence LateInternalPhysicalExchange LateInternalPhysicalExchangeLaw
open MainPrivateGenusLimit (Rough)
open scoped Classical BigOperators Topology

set_option maxHeartbeats 7500000
set_option maxRecDepth 20000

def errorRate (N : ℕ) : ℝ := 8*LateInternalCountTail.charge*(D N)^(-7*B N)

/-- Price every descendant that appears in a single physical parent
octave, before taking a harmonic sum or choosing depth constants. -/
theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀j : ℕ,
    let e:=levelBits k N (j+1)
    ∀[NeZero N],Odd N → Rough N →
    ∀ P : ℕ,2^cut k N e≤P → 2*P≤2^e →
    ∀n,n+2=mainDegree N → ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(A : BaseFamily N n (M N) b) (large : 64≤N.size),0<envSize (M N) → ∀bad : Bad k N,
    let u:=originalSampler k N large
    fieldMean (M N) (n+2) u (fun Q r xs=>parentTotal e P bad (A.form Q r) Q r xs) ≤
      ∑q : Child k N e,((D N)^(23:ℝ)/(q.val:ℝ))*
        (3*markedMean (q:=q.val) u (M N) A.form
          (fun Q r t xs=>if bad q.incoming Q r t xs then 1 else 0)+6*sqrt (errorRate N)) := by
  filter_upwards [LateInternalPhysicalExchangeLaw.original late,LateInternalOriginalDebit.all late rh grh]
    with N exchange price
  intro j e nz odd rough P bot top n dn b irr mon bd A large env bad u
  refine (exchange rough n e P A large bad).trans ?_
  apply sum_le_sum
  intro q _
  letI : Fact q.incoming.val.Prime := ⟨(childData q).1⟩
  have term := price j odd rough q.incoming (childData q).2.2 P bot top n dn irr mon bd A large env
    (bad q.incoming) (fun Q r t xs=>band k N e P (A.form Q r) Q r t xs)
    (fun Q r t xs=>@bounded n q.incoming.val _ k N e P bot top (A.form Q r) Q r t xs)
  exact term

end LateInternalPhysicalExchangePrice
