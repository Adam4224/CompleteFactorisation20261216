module

public import PhysicalRationalEpochTape
public import OriginalPhysicalSetupPool
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. The actual field scanner checks the prime denominator
before reading the offset, so a proper divisor return survives even
when a later rational stage would exhaust. -/
noncomputable section
namespace PhysicalRationalGcd

open PhysicalRationalBits OriginalAuxiliaryPool
open OriginalPhysicalSetupPool FifthIncoming
open FieldIncidences (Form)
open MainInternalChildLoop (Outcome)
open GuardedPublicDependency (guardUnit Failure)
open scoped Classical
open PhysicalFieldSetup (stopFailure)
open private denominatorRoom from OriginalPhysicalSetupPool
set_option maxHeartbeats 2600000
set_option maxRecDepth 14500

structure Packet (M b : ℕ) where
  words : DrawBits M (b^3) (b^2)
  coeffs : List (Option ℤ)

def received (test : ℕ→Bool) {M b : ℕ} (slot : Packet M b) : Option FieldDraw :=
  (drawBits test M (b^3) (b^2) slot.words).map (fun env=>(env.1,env.2,slot.coeffs))

def slot (test : ℕ→Bool) {N n M b : ℕ} [NeZero N]
    (base : ℕ→ℕ→Form (n+2)) (t : Packet M b) : Outcome N (Form (n+2)) :=
  match prime test M (b^3) t.words.1 with
  | none => .failed
  | some Q =>
    match guardUnit (Q : ZMod N) with
    | .error e => stopFailure e
    | .ok _ =>
      match offset M (b^2) t.words.2 with
      | none => .failed
      | some r => PhysicalFieldSetup.run Q r (base Q r) t.coeffs

theorem firstFactor (test : ℕ→Bool) {N n M b : ℕ} [NeZero N]
    (base : ℕ→ℕ→Form (n+2)) (t : Packet M b) (Q d : ℕ)
    (hq : prime test M (b^3) t.words.1=some Q)
    (proper : GuardedPublicDependency.ProperDivisor N d)
    (g : guardUnit (Q:ZMod N)=.error (.factor d proper)) :
    slot test base t=.factor d ⟨proper.2.1,proper.2.2,proper.1⟩ := by
  simp only [slot,hq,g,stopFailure]

theorem primeNonzero (test : ℕ→Bool) (correct : ∀ p,test p=true ↔ p.Prime)
    {N degree M b : ℕ} [NeZero N] (m2 : 2≤M) (d3 : 3≤degree)
    (bound : M^degree≤N) (t : Packet M b) (Q : ℕ)
    (h : prime test M (b^3) t.words.1=some Q) : (Q : ZMod N)≠0 := by
  have room := denominatorRoom m2 d3 bound (prime_support test correct _ _ _ _ h)
  intro z
  have dvd := (ZMod.natCast_eq_zero_iff Q N).mp z
  exact not_le_of_gt room.2 (Nat.le_of_dvd ((by decide : 0<1).trans room.1) dvd)

theorem slot_eq (test : ℕ→Bool) {N n M b : ℕ} [NeZero N]
    (base : ℕ→ℕ→Form (n+2)) (t : Packet M b) (a : FieldDraw)
    (ok : received test t=some a) :
    slot test base t=physical (N:=N) base a := by
  cases hq : prime test M (b^3) t.words.1 with
  | none =>
    simp only [received,drawBits,hq,Option.bind_none,Option.map_none] at ok
    cases ok
  | some Q =>
    cases hr : offset M (b^2) t.words.2 with
    | none =>
      simp only [received,drawBits,hq,hr,Option.bind_some,Option.map_none] at ok
      cases ok
    | some r =>
      simp only [received,drawBits,hq,hr,Option.bind_some,Option.map_some,Option.some.injEq] at ok
      rw [←ok]
      simp only [slot,physical,hq,PhysicalFieldSetup.run]
      cases guardUnit (Q : ZMod N) <;> simp [hr]

def supportedAux (test : ℕ→Bool) {M b : ℕ} : List (Packet M b)→Option (List FieldDraw)
  | [] => some []
  | t::tt => (received test t).bind fun z=>(supportedAux test tt).map (fun zs=>z::zs)

def auxRun (test : ℕ→Bool) {N n M b : ℕ} [NeZero N] (base : ℕ→ℕ→Form (n+2)) :
    List (Packet M b)→Outcome N (List (Form (n+2)))
  | [] => .row []
  | t::ts =>
    match slot test base t with
    | .failed => .failed
    | .factor d pr => .factor d pr
    | .row f =>
      match auxRun test base ts with
      | .failed => .failed
      | .factor d pr => .factor d pr
      | .row fs => .row (f::fs)

theorem aux_eq (test : ℕ→Bool) {N n M b : ℕ} [NeZero N] (base : ℕ→ℕ→Form (n+2))
    (ts : List (Packet M b)) (as : List FieldDraw) (h : supportedAux test ts=some as) :
    auxRun test base ts=OriginalPhysicalSetupPool.auxRun (physical (N:=N) base) as := by
  induction ts generalizing as with
  | nil =>
    simp only [supportedAux,Option.some.injEq] at h
    subst as
    rfl
  | cons t ts ih =>
    unfold supportedAux at h
    cases done : received test t with
    | none => rw [done] at h; cases h
    | some a =>
      cases tail : supportedAux test ts with
      | none => rw [done,tail] at h; cases h
      | some as' =>
        simp only [done,tail,Option.bind_some,Option.map_some,Option.some.injEq] at h
        rw [←h]
        simp only [auxRun,OriginalPhysicalSetupPool.auxRun,slot_eq test base t a done,ih as' tail]
        rfl

def run (test : ℕ→Bool) {N n m A B b : ℕ} [NeZero N]
    (main : ℕ→ℕ→Form (n+2)) (aux : ℕ→ℕ→Form (m+2)) (p : Packet A b) (ps : List (Packet B b)) :
    Outcome N (Form (n+2)×List (Form (m+2))) :=
  match slot test main p with
  | .failed => .failed
  | .factor d pr => .factor d pr
  | .row f =>
    match auxRun test aux ps with
    | .failed => .failed
    | .factor d pr => .factor d pr
    | .row fs => .row (f,fs)

theorem completed (test : ℕ→Bool) {N n m A B b : ℕ} [NeZero N]
    (main : ℕ→ℕ→Form (n+2)) (aux : ℕ→ℕ→Form (m+2))
    (p : Packet A b) (ps : List (Packet B b)) (a : FieldDraw) (as : List FieldDraw)
    (h : received test p=some a) (hs : supportedAux test ps=some as) :
    run test main aux p ps=execute (physical (N:=N) main) (physical (N:=N) aux) a as := by
  simp only [run,execute,slot_eq test main p a h,aux_eq test aux ps as hs]
  rfl

theorem payoff_lower (test : ℕ→Bool) {N n m A B b : ℕ} [NeZero N]
    (main : ℕ→ℕ→Form (n+2)) (aux : ℕ→ℕ→Form (m+2))
    (p : Packet A b) (ps : List (Packet B b))
    (score : Outcome N (Form (n+2)×List (Form (m+2)))→ℝ) (nonneg : ∀w,0≤score w) :
    (match received test p,supportedAux test ps with
      | some a,some as => score (execute (physical (N:=N) main) (physical (N:=N) aux) a as)
      | _,_ => 0)≤score (run test main aux p ps) := by
  cases h : received test p with
  | none => exact nonneg _
  | some a =>
    cases hs : supportedAux test ps with
    | none => exact nonneg _
    | some as => exact (congrArg score (completed test main aux p ps a as h hs)).symm.le

end PhysicalRationalGcd
