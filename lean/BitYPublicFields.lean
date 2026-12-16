module

public import BitYPublicAttempt
public import BitYPublicQueue

@[expose] public section

/-! A simultaneous correctness proof on unrestricted arguments and
a time bound on the same code under explicit source and lookup clocks. -/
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

namespace Fields
open BitAuxiliaryPaidMounted (source)
open LateAuxiliaryOrderedPivot (Draw)
open BitPublicPaidPivot (fields)
open ReachedAuxiliaryPivot (tag)

variable {run t v F B ρ : T} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {fee tick N n p K U : ℕ} {S : Schedule} {xs : List Draw}
  {forms : Fin xs.length → FieldIncidences.Form (n+2)}
  {bad : Fin xs.length → ℤ} {on : Prop}

def budget (m tick U : ℕ) := m*(tick+U)+m
def bill (m n tick K U : ℕ) := Scan.price m (budget m tick U) (cost n K) + 23

theorem count_body (calls : Calls on run rh grh fee tick N S t xs forms F bad B p K U)
    (hx : RL RDraw xs v) (bits : List Bool) (ρ : T) :
    Scan.Result on (RDatum xs.length) (bill xs.length n tick K U)
      (body run) (cap run fee tick N t v n F B ρ p bits)
      (fields rh grh fee tick N S xs forms bad p bits) (xs.length*(tick+U)) := by
  rw [same]
  let e := cap run fee tick N t v n F B ρ p bits
  have a : Within .arg e (.bits bits) 2 := .arg
  have x : Within (index 5) e v 12 := indexed 5 rfl
  obtain ⟨z,j,hz,r,h⟩ := Scan.loop_run (tick:=tick) (M:=budget xs.length tick U)
    (attempts calls bits ρ) hx rfl (Nat.le_add_right _ _) (by unfold budget; omega) bits
  refine ⟨_,_,Within.app .lam (x.mk (Within.literal.mk a)) hz,r,fun o=>⟨?_,(h o).2⟩⟩
  have j' := (h o).1
  unfold bill
  omega

abbrev Rule := Arrow (BitXCode.Erased RiemannHypothesis) fun _ =>
  Arrow (BitXCode.Erased CharacterAbel.GRH) fun _ => Arrow RN fun _ => Arrow RN fun _ =>
  Arrow RN fun N => Arrow RSchedule fun _ => Arrow (RL RDraw) fun xs =>
  Arrow RN fun {n} => Arrow (RForms xs.length n) fun _ => Arrow (RBads xs.length) fun _ =>
    Queue.RPrime N xs.length

theorem realizes (h : ∀ ρ, Realizes SourceRule BitAuxiliaryPaidMounted.source run ρ)
    (ρ : T) : Realizes Rule fields (code run) ρ := by
  apply Realizes.lam
  rintro rh _ rfl
  apply Realizes.lam
  rintro grh _ rfl
  apply Realizes.lam
  rintro fee _ rfl
  apply Realizes.lam
  rintro tick _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  intro S t hs
  apply Realizes.lam
  intro xs v hx
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro forms F hf
  apply Realizes.lam
  intro bad B hb
  apply Realizes.lam
  rintro p _ rfl
  apply Realizes.lam
  intro bits w hw
  obtain rfl := input_eq hw
  have calls : Calls False run rh grh fee tick N S t xs forms F bad B p 0 0 := by
    intro i
    obtain ⟨a,ha,ra⟩ := hf i _ rfl
    obtain ⟨_,hb,rfl⟩ := hb i _ rfl
    obtain ⟨j,hj⟩ := app_call ha
    obtain ⟨l,hl⟩ := app_call hb
    exact ⟨a,j,l,0,hj,hl,source_correct h hs ra,False.elim⟩
  obtain ⟨z,_,ev,r,_⟩ := count_body calls hx bits ρ
  exact ⟨z,ev.value,r⟩

def closure (run : T) (fee tick N : ℕ) (t v : T) (n : ℕ) (F B ρ : T) :=
  T.pair (.lam (body run)) (capture run fee tick N t v n F B ρ)

theorem primes {ps : List ℕ} (hx : RL RDraw xs v) (ρ : T)
    (calls : ∀ p ∈ ps, Calls True run rh grh fee tick N S t xs forms F bad B p K U) :
    Queue.PrimeCalls True (fields rh grh fee tick N S xs forms bad)
      (closure run fee tick N t v n F B ρ) ps
      (1+bill xs.length n tick K U) (xs.length*(tick+U)) := by
  intro p hp bits
  obtain ⟨z,j,ev,r,h⟩ := count_body (calls p hp) hx bits ρ
  exact ⟨_,_,_,_,Call.body Within.lam,Call.body ev,r,
    fun o => ⟨Nat.add_le_add_left (h o).1 _,(h o).2⟩⟩

theorem mount {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : T} {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 : ℕ}
    (h0 : Within a0 ρ .nil i0)
    (h1 : Within a1 ρ .nil i1)
    (h2 : Within a2 ρ (num fee) i2)
    (h3 : Within a3 ρ (num tick) i3)
    (h4 : Within a4 ρ (num N) i4)
    (h5 : Within a5 ρ t i5)
    (h6 : Within a6 ρ v i6)
    (h7 : Within a7 ρ (num n) i7)
    (h8 : Within a8 ρ F i8)
    (h9 : Within a9 ρ B i9) :
    Within (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (code run) a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) ρ
      (closure run fee tick N t v n F B ρ) (i0+i1+i2+i3+i4+i5+i6+i7+i8+i9+21) := by
  exact (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app .lam h0 .lam) h1 .lam) h2 .lam) h3 .lam) h4 .lam) h5 .lam) h6 .lam) h7 .lam) h8 .lam) h9 .lam).mono (by omega)

end Fields
end BitYPublic
#print axioms BitYPublic.Fields.realizes
#print axioms BitYPublic.Fields.primes
#print axioms BitYPublic.Fields.mount
