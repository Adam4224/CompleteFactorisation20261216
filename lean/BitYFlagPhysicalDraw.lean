module

public import BitYFlagDrawAccess

@[expose] public section

/-! The genuine installed base callbacks determine the numerical
coefficients and hence their bit-width bound. -/
namespace BitYFlag
open BitXCode BitYCost
open NativeMixedLedger (Family FieldSlot)
open BitYSetup (RSeed)
open BitYProbeCount (RProposal RNumbers FinCalls)
open BitYFamily (I Q slot Lookups)
open LateOpenedProbePayoff (Data)
open LateOpenedFamilyBudget (levels)
open NativeLateMainJointLaw (Tape)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateUniformProbeFamily (width)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open BitPublicResidentField (family)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000
noncomputable section

open BitYSparseCode (push idx)
open BitYBaseCalls (Coefficients)
open BitYProbeCount (evaluation_unique)
open LateOpenedFieldColumns (ofDraw)
open FifthIncoming (fieldPrimes offsets)
variable {N n k m H C K : ℕ} {d x y t b u : T}

open BitYSetup.Field (formBits baseForm)

theorem integer_unique {i j : ℤ} (h : integer i=integer j) : i=j := by
  obtain ⟨v,_,g⟩ := int_decEq .nil
  obtain ⟨w,_,g⟩ := g i _ rfl
  obtain ⟨_,a,rfl⟩ := g i _ rfl
  obtain ⟨_,b,rfl⟩ := g j _ h
  have eq := apply_unique a b
  change T.bit (decide (i=i))=T.bit (decide (i=j)) at eq
  by_contra e
  rw [decide_eq_true rfl,decide_eq_false e] at eq
  cases eq

variable {S : Seed N n H} {z : Tape}
theorem computed_draw (seed : Coefficients N n x) (ht : RTape z t) (ρ : T) :
    ∃ v, Within drawBody (push (drawArg n x t) drawBody ρ) v (buildFee N n z.1.1 z.1.2) ∧
      ∀ i : Fin (n+2+1), Call v.right.right.left (num i.val)
        (integer (BitYSetup.Field.baseForm N n z.1.1 z.1.2 i))
        (BitYBaseCalls.fee N n z.1.1 z.1.2+60) := by
  let env := push (drawArg n x t) drawBody ρ
  have a : Within .arg env (.pair (num n) (.pair x t)) 2 := .arg
  have g := a.right.left.snd.snd.snd.snd.fst
  have w := a.right.right
  obtain ⟨_,_,eq,rfl,rfl⟩ := ht.1
  have l := w.fst
  rw [eq] at l
  obtain ⟨γ,di⟩ := BitYBaseCalls.digits_counted seed.1 g.fst l.left l.right
  obtain ⟨η,ν,co⟩ := BitYBaseCalls.correction_counted seed.2 g.snd.fst l.left l.right
  let v := BitYBaseCalls.built n z.1.1 z.1.2 (BitYDigit.capture z.1.1 z.1.2 (n+2) N γ)
    (BitYCorrection.saved (BitYBaseCalls.request N n z.1.1 z.1.2 η) ν) env
  refine ⟨.pair (num z.1.1) (.pair (num z.1.2) (.pair v (.pair t.right.left .nil))),?_,
    fun i=>BitYBaseCalls.fixed N n z.1.1 z.1.2 γ η ν env i⟩
  refine (l.left.mk (l.right.mk ((Within.app (Within.app (Within.app (Within.app
    (Within.app .lam a.left .lam) l.left .lam) l.right .lam) di .lam) co .lam).mk
    (w.snd.fst.mk .literal)))).mono ?_
  unfold buildFee
  omega


theorem priced_draw (hq : z.1.1∈fieldPrimes H) (hr : z.1.2∈offsets H)
    (hs : RSeed N n H S x) (seed : Coefficients N n x) (ht : RTape z t) (ρ : T) :
    let P := ofDraw S z hq hr
    ∃ v, Within drawBody (push (drawArg n x t) drawBody ρ) v (buildFee N n P.Q P.r) ∧
      RProposal N n P v ∧
      ∀ i : Fin (n+2+1),Call v.right.right.left (num i.val)
        (integer (P.base i)) (BitYBaseCalls.fee N n P.Q P.r+60) ∧
        (P.base i).natAbs.size ≤ formBits N n P.Q P.r := by
  intro P
  obtain ⟨v,hv,a⟩ := computed_draw seed ht ρ
  obtain ⟨u,hu,r⟩ := draw_exact (hq:=hq) (hr:=hr) hs ht ρ
  have eq := evaluation_unique hu hv.value
  subst u
  refine ⟨v,hv,r,?_⟩
  intro i
  obtain ⟨_,ev,rfl⟩ := r.2.2.1 i _ rfl
  have c : P.base i = baseForm N n P.Q P.r i := integer_unique (apply_unique ev (a i).value)
  rw [c]
  exact ⟨a i,BitYSetup.Field.base_bound ..⟩

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.priced_draw
