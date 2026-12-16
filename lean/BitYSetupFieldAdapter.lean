module

public import BitYSetupFieldFinish

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open BitXCode (index)
namespace Field


variable {run : T} (hrun : ∀ ρ, Realizes RunR (@BitNumericalFieldSetup.run) run ρ)

theorem weaken {N n : ℕ} {R : Rel (Accepted n)}
    (weak : ∀ a v, Strong n a v → R a v)
    {out : Outcome N (Accepted n)} {v : T}
    (h : OutcomeR N (Strong n) out v) : OutcomeR N R out v := by
  cases out with
  | failed => exact h
  | factor d cert => exact h
  | row a => exact ⟨h.1,weak a _ h.2.1,trivial⟩

include hrun

theorem entry {N n : ℕ} [NeZero N] {base : ℕ → ℕ → Form (n+2)}
    {head : Outcome N (ℕ×ℕ)} {xs : List (Option ℤ)} {u w b ρ : T}
    (hN : get ρ 5 = num N) (hn : get ρ 4 = num n)
    (hb : get ρ 2 = b) (hh : get ρ 1 = u) (hx : get ρ 0 = w)
    (ib : InitR n base b) (ih : OutcomeR N (RP RN RN) head u) (ix : RL (RO RI) xs w) :
    Realizes (OutcomeR N (Strong n)) (BitNumericalFieldSetup.finish base head xs)
      (finishBody run) ρ := by
  have e := lookup_frame 1 u hh
  cases head with
  | failed => exact failed ih e
  | factor d cert => exact factor ih e
  | row q =>
    obtain ⟨Q,r⟩ := q
    apply row ih e
    have pair : RP RN RN (Q,r) u.right.left := ih.2.1
    have y : Eval (val (index 1)) ρ (.pair (num Q) (num r)) := by
      obtain ⟨a,b,h,rfl,rfl⟩ := pair
      exact h ▸ e.snd.fst
    have a : Realizes RN Q (.fst (val (index 1))) ρ := ⟨_,y.left,rfl⟩
    have d : Realizes RN r (.snd (val (index 1))) ρ := ⟨_,y.right,rfl⟩
    have bas : Realizes (InitR n) base (index 2) ρ := ⟨_,lookup_frame 2 _ hb,ib⟩
    have x : Realizes RN N (index 5) ρ := ⟨_,lookup_frame 5 _ hN,rfl⟩
    have k : Realizes RN n (index 4) ρ := ⟨_,lookup_frame 4 _ hn,rfl⟩
    have ns : Realizes (RL (RO RI)) xs .arg ρ := ⟨_,lookup_frame 0 _ hx,ix⟩
    have start := (((hrun ρ).app x).app k).app (erased (inferInstance : NeZero N) ρ)
    obtain ⟨v,ev,good⟩ := ((((start.app a).app d).app ((bas.app a).app d)).app ns)
    obtain ⟨z,ez,hz⟩ := done _ good hn hh pair hx ix
    refine ⟨z,.app .lam ev ez,?_⟩
    unfold BitNumericalFieldSetup.finish
    dsimp only
    generalize BitNumericalFieldSetup.run (N:=N) Q r (base Q r) xs = out at good hz ⊢
    cases out <;> exact hz

theorem rule (R : ∀ n, Rel (Accepted n)) (weak : ∀ n a v, Strong n a v → R n a v)
    (ρ : T) : Realizes (FinishR R) (@BitNumericalFieldSetup.finish) (finish run) ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro inst _ rfl
  apply Realizes.lam
  intro base b hb
  apply Realizes.lam
  intro head h hh
  apply Realizes.lam
  intro xs x hx
  let t := finishBody run
  let z := frame x t (frame h (lambdas 1 t) (frame b (lambdas 2 t) (frame .nil (lambdas 3 t)
    (frame (num n) (lambdas 4 t) (frame (num N) (lambdas 5 t) ρ)))))
  obtain ⟨v,e,hv⟩ := entry hrun (ρ:=z) rfl rfl rfl rfl rfl hb hh hx
  exact ⟨v,e,weaken (weak n) hv⟩

theorem realizes (ρ : T) : Realizes (FinishR Row)
    (@BitNumericalFieldSetup.finish) (finish run) ρ :=
  rule hrun Row (fun _ _ _ h => h.1) ρ

theorem priced (ρ : T) : Realizes (FinishR Strong)
    (@BitNumericalFieldSetup.finish) (finish run) ρ :=
  rule hrun Strong (fun _ _ _ h => h) ρ

end Field
end
end BitYSetup
#print axioms BitYSetup.Field.realizes
#print axioms BitYSetup.Field.priced
