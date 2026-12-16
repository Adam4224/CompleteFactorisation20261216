module

public import ReachedPublicCursor
public import RoughAdaptiveClassTransfer

@[expose] public section

/-! Astra 6.2. A single advancing fair tape runs the shared private class,
the reached public slot at each numerical endpoint, and the final public
phase. The latter sees only the retained public rows. Budget indices bound
all class calls, including the initial shared draw. -/
noncomputable section
namespace ReachedPrivatePlan
open FairStoppedSuffix FairStoppedSuffix.Reader AdaptiveClassDraw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological
open PrivateChronologicalLinear MainPrivateScreenScan MainPrivateStoppedDriver
open LateAddressedSlots LateNumericPrivateDriver PrivateWordProduct
open NativeMixedLedger LiteralReachedArchive LiteralCompletedBackend
open MainPrivateStoppedDriver (keep)
open scoped Classical Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

def publicRead {α β : Type} {n : ℕ} : Reader β → (β → Plan α n) → Plan α n
  | .done x,k => k x
  | .draw l r,k => .flip (publicRead l k) (publicRead r k)

theorem public_mean {α β : Type} [Fintype α] {n : ℕ} (r : Reader β) (k : β → Plan α n) :
    ideal (publicRead r k)=r.mean (fun x=>ideal (k x)) := by
  induction r <;> simp_all [publicRead,ideal,mean]

def terminal {α : Type} (n : ℕ) (r : Reader Bool) : Plan α n := publicRead r Plan.stop

variable {N raw k : ℕ} [NeZero N]

def finish (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N k))
    (shared : ℕ) (what : ReachedPublicCursor.Private N) : Reader Bool :=
  match what with
  | .factor d _ => .done (LiteralChronologicalBackend.verify (N:=N) d).isSome
  | .exhausted _ => .done false
  | .returned _ kept result scalars =>
    match result with
    | .factor _ => .done true
    | .exhaustion _ | .invalidNorm => .done false
    | .rows =>
      match LiteralReachedArchive.readSlots kept with
      | none => .done false
      | some rows => (afterRows rows).bind fun z=>.done (match z with
        | .factor _ _ => true | .failed => false
        | .row (F,pivots,bits) => (continuePayload ⟨rows,pivots⟩ F shared scalars bits).isSome)

abbrev Screen (N : ℕ) := ℕ → Counts → ℕ → Reader (SlotReply N Records)

def body (readSlot : Screen N) (caps : Caps) (I : PairCode) :
    (n : ℕ) → ℕ → Counts → (ReachedPublicCursor.Private N → Reader Bool) →
      Plan (Reduced N) n
  | 0,_,used,deliver => terminal 0 (if caps.rows≤used.rows
      then deliver (.returned [] [] .rows []) else deliver (.returned [] [] (.exhaustion .raw) []))
  | n+1,b,used,deliver =>
    if caps.rows≤used.rows then terminal (n+1) (deliver (.returned [] [] .rows [])) else
    .ask fun t =>
      match step N I (.ofAccepted t) with
      | .factor d => terminal n (deliver (.factor d [b]))
      | .accepted row =>
        publicRead (readSlot b used row.endpoint.a) fun reply =>
          let more := fun out => deliver (prepend b (fun _=>keep reply) row out)
          match reply with
          | .discarded c | .retained c _ => body readSlot caps I n (b+1) c more
          | .halted r => terminal n (more (.returned [] [] r []))

def plan (readSlot : Screen N) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N k)) :
    Plan (Reduced N) (raw+1) :=
  .ask fun t=>
    let I:=PairCode.ofAccepted t
    match guard N I.a with
    | some d => terminal raw (finish afterRows I.a (.factor d []))
    | none => body readSlot caps I raw 0 zeroCounts (finish afterRows I.a)

theorem bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in Filter.atTop, Odd N → 3≤KalaiOuterAcceptance.scale N →
    ∀[NeZero N] {k raw r : ℕ}, 2≤r → 2*(raw+1)*(19+4*KalaiOuterAcceptance.scale N)≤2^r →
    ∀(readSlot : Screen N) (caps : Caps)
      (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N k)),
    let K:=KalaiOuterAcceptance.scale N
    let L:=PhysicalRectangleRatio.limits K r (ClassSamplerPrecision.count K r)
    let p:=plan readSlot caps afterRows
    ∃ B : ℕ, ∀ m, B≤m →
      (1-((19:ℝ)+4*K)*ClassSamplerPrecision.eps r)^(raw+1)*ideal p ≤
        uniform m (fun w=>score (AdaptiveClassTape.execute
          (KalaiBinaryClassCursor.accepted rh grh N L) p w).1) := by
  filter_upwards [RoughAdaptiveClassTransfer.original rh grh] with N h
  intro odd large nonzero k raw r acc precision readSlot caps afterRows
  exact h odd large r (raw+1) acc (by omega) precision (plan readSlot caps afterRows)

end ReachedPrivatePlan
set_option linter.hashCommand false in
#print axioms ReachedPrivatePlan.bound
