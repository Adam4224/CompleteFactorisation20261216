module

public import BitYFlagSource
public import BitYFixedCall

@[expose] public section

/-! Reconstruct the resident proposal from its seed and the accepted
draw. The public proposal reads precisely the tape and base selected by
the field slot. -/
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

def drawArg (n : ℕ) (x t : T) := T.pair (num n) (.pair x t)

noncomputable def drawBody : T :=
  let s := T.fst (.snd .arg)
  let base := T.fst (.snd (.snd (.snd (.snd s))))
  let z := T.snd (.snd .arg)
  let q := T.fst (.fst z)
  let r := T.snd (.fst z)
  let get := fun c=>T.app (.app c q) r
  let fixed := T.app (.app (.app (.app (.app YPrograms.code.FifthSourcePairCase.fixed
    (.fst .arg)) q) r) (get (.fst base))) (get (.fst (.snd base)))
  .mk q (.mk r (.mk fixed (.mk (.fst (.snd z)) (.literal .nil))))

variable {S : Seed N n H} {z : Tape} {hq : z.1.1∈fieldPrimes H} {hr : z.1.2∈offsets H}

theorem draw_exact (hs : RSeed N n H S x) (ht : RTape z t) (ρ : T) :
    Realizes (RProposal N n) (ofDraw S z hq hr) drawBody
      (push (drawArg n x t) drawBody ρ) := by
  let env := push (drawArg n x t) drawBody ρ
  have a : Within .arg env (.pair (num n) (.pair x t)) 2 := .arg
  have g := a.right.left.snd.snd.snd.snd.fst
  have w := a.right.right
  obtain ⟨u,v,eq,hu,hv⟩ := ht.1
  have l := w.fst
  rw [eq] at l
  have degree : Realizes RN n (.fst .arg) env := ⟨_,a.left.value,rfl⟩
  have q : Realizes RN z.1.1 (.fst (.fst (.snd (.snd .arg)))) env := ⟨_,l.left.value,hu⟩
  have r : Realizes RN z.1.2 (.snd (.fst (.snd (.snd .arg)))) env := ⟨_,l.right.value,hv⟩
  let base := T.fst (.snd (.snd (.snd (.snd (.fst (.snd .arg))))))
  have c : Realizes BitYSetup.RBase S.base.c (.fst base) env :=
    ⟨_,g.fst.value,hs.2.2.2.2.1.1⟩
  have e : Realizes BitYSetup.RBase S.base.e (.fst (.snd base)) env :=
    ⟨_,g.snd.fst.value,hs.2.2.2.2.1.2.1⟩
  obtain ⟨f,g,hf⟩ := (((((YPrograms.correct.FifthSourcePairCase.fixed env).app degree).app
    q).app r).app ((c.app q).app r)).app ((e.app q).app r)
  exact ⟨_,.mk l.left.value (.mk l.right.value (.mk g (.mk w.snd.fst.value (.literal (v:=.nil))))),
    hu,hv,hf,ht.2.1,rfl,rfl,rfl,rfl,trivial⟩

noncomputable def buildFee (N n q r : ℕ) := BitYBaseCalls.setup n+BitYBaseCalls.price N n q r+130

theorem draw_paid (seed : Coefficients N n x) (ht : RTape z t) (ρ : T) :
    ∃ v, Within drawBody (push (drawArg n x t) drawBody ρ) v (buildFee N n z.1.1 z.1.2) ∧
      ∀ i : Fin (n+2+1), ∃ y, Call v.right.right.left (num i.val) y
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
    fun i=>⟨_,BitYBaseCalls.fixed N n z.1.1 z.1.2 γ η ν env i⟩⟩
  refine (l.left.mk (l.right.mk ((Within.app (Within.app (Within.app (Within.app
    (Within.app .lam a.left .lam) l.left .lam) l.right .lam) di .lam) co .lam).mk
    (w.snd.fst.mk .literal)))).mono ?_
  unfold buildFee
  omega

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.draw_paid
