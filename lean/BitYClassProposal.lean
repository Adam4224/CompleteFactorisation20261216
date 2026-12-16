module

public import BitYClassLabel
public import BitYClassUse
public import BitYPreResidue

@[expose] public section

/-! Only legal rectangles are reached. Charge the scale, the label
cursor, and both stages of the reached rectangle on exactly its tail. -/
namespace BitYClassProposal
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
open BitYPrivate (drawLimitTree)
open BitYMetadata (rootFee sqrt_counted clog_counted)
open BitYPre (mul_apply)
open KalaiOuterAcceptance (scale)
open KalaiClassLaw (cap)
open KalaiBinaryClassCursor (Limits label)
open BitYClassRetry (Attempts frame propose)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 4600000

noncomputable def worker :=
  (((((((YPrograms.code.KalaiBinaryClassCursor.rectangle.app T.nil.literal).app T.nil.literal).app
    (index 3)).app (index 1)).app (T.arg.fst.lam.app (index 0))).app
    (T.arg.snd.lam.app (index 0))).app (index 2))

noncomputable def choose :=
  ((BitYClassBind.body.lam.lam.lam.app ((YPrograms.code.KalaiBinaryClassCursor.label.app (index 0)).app
    ((index 0).fst.lam.app (index 1)))).app worker.lam)

noncomputable def start :=
  choose.lam.app ((clogCode.app (num 2).literal).app (YPrograms.code.KalaiClassLaw.cap.app (index 1)))

theorem installed : YPrograms.code.KalaiBinaryClassCursor.propose = curry 4 start := rfl

noncomputable def env (ρ : T) (N : ℕ) (L : Limits) :=
  push (num (scale N)) choose (put [.nil,.nil,num N,drawLimitTree L] (curry 4 start) (frame ρ N L))

noncomputable def cost (N : ℕ) (L : Limits) :=
  rootFee (4*N).size+rootFee (cap N).size+250*N.size+30*(cap N).size+
    BitYClassLabel.setup (scale N)+BitYClassLabel.price (scale N) L.blocks + 1200

def Boxes (N : ℕ) (L : Limits) (ρ : T) (K : ℕ) :=
  ∀ i j, 2*i+j ≤ scale N → ∃ g u v,
    Call (.pair worker (env ρ N L)) (.pair (num i) (num j)) g u ∧
    (∀ t : List Bool, ∃ z, Call g (.bits t) z v) ∧ u+v≤K

theorem attempts {N K : ℕ} {L : Limits} {ρ : T} (h : Boxes N L ρ K) :
    Attempts N L ρ (K+cost N L) := by
  let d := frame ρ N L
  let x := put [.nil,.nil,num N,drawLimitTree L] (curry 4 start) d
  let e := env ρ N L
  have n := idx 1 (num N) (env:=d) rfl
  have l := idx 0 (drawLimitTree L) (env:=d) rfl
  have m := mul_apply (Within.literal (y:=num 4)) (Within.arg (x:=num N)
    (f:=T.pair (sqrtCode.app ((mulCode.app (num 4).literal).app (index 0))) x))
  have s := Within.app Within.lam (idx 1 (num N) (env:=x) rfl) (sqrt_counted m)
  have a := clog_counted (Within.literal (y:=num 2)) s
  have blocks : Within ((index 0).fst.lam.app (index 1)) e (num L.blocks) 9 :=
    Within.app .lam (idx 1 (drawLimitTree L) (env:=e) rfl) Within.arg.left
  have r := BitYClassLabel.ready (idx 0 (num (scale N)) (env:=e) rfl) blocks
  have ready := BitYClassBind.start r (Within.lam (p:=worker))
  refine ⟨BitYClassBind.saved (BitYClassLabel.cursor (scale N) L.blocks e) (.pair worker e) e,?_,?_⟩
  · unfold propose
    rw [installed]
    exact (Within.app (.app (.app (.app .lam .literal .lam) .literal .lam) n .lam) l
      (.app .lam a ready)).mono (by unfold cost cap; rw [show Nat.size 4=3 by decide]; omega)
  · intro w
    have q := BitYClassLabel.run (scale N) L.blocks e w
    cases eq : (label (scale N) L.blocks w).1 with
    | none =>
      rw [eq] at q
      exact ⟨_,(BitYClassBind.stop q (.pair worker e) e).mono (by unfold cost; omega)⟩
    | some v =>
      obtain ⟨i,j⟩ := v
      rw [eq] at q
      obtain ⟨g,u,v,make,call,le⟩ := h i j (BitYClassLabel.legal_label eq)
      obtain ⟨z,c⟩ := call (label (scale N) L.blocks w).2
      exact ⟨z,(BitYClassBind.success q make c e).mono (by unfold cost; omega)⟩
end
end BitYClassProposal
#print axioms BitYClassProposal.attempts
