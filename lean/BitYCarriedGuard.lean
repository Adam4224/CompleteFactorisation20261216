module

public import BitYCarriedStages
public import BitYGuardConvert

@[expose] public section

/-! Only the successful coefficient cap enters prepareAll. The other
branch returns the whole input suffix without asking for any root. -/
noncomputable section
namespace BitYCarried
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx)
open BitYBackend (Rate Cost)
open KalaiClassLaw (disc cap)
open KalaiBinaryClassCursor (Limits)
open KalaiLocalRootCRT (PrimePower moduli)
open KalaiPhysicalFilter (CoprimeChain modulus)
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 26000
variable {N K : ℕ} {L : Limits}

noncomputable def afterDisc := runBody.right.left.right
noncomputable def decision := afterDisc.right.left.right
noncomputable def inside := decision.right.right.right
noncomputable def test := T.app (.app leCode (index 0))
  (.app YPrograms.code.KalaiClassLaw.cap (index 7))
noncomputable def reject := T.app (.app pairCode (.literal .nil)) (index 2)

theorem afterDisc_eq : runBody =
    .app (.lam afterDisc) (.app YPrograms.code.KalaiClassLaw.disc (index 5)) := rfl

theorem decision_eq : afterDisc =
    .app (.lam decision) (.app modulusCode (.app moduliCode (index 5))) := rfl

theorem inside_eq : decision = .branch test reject inside := rfl

noncomputable def readyEnv (N : ℕ) (L : Limits) (fs : List PrimePower) (bits : List Bool) (ρ : T) :=
  push (num (modulus (moduli fs))) decision
    (push (integer (disc N)) afterDisc (runEnv N L fs bits ρ))

def Inside (N : ℕ) (L : Limits) (K : ℕ) :=
  ∀ fs, Fits (room N) fs → CoprimeChain (moduli fs) → modulus (moduli fs) ≤ cap N →
    ∀ bits ρ, ∃ y, Within inside (readyEnv N L fs bits ρ) y K

def entryFee (N K : ℕ) := K+preCost N (room N)+BitYGuarded.discFee N+200

theorem entryFee_rate {X : ℕ → Type} {f : Cost X} {a : ℝ} (r : Rate a f) :
    Rate a (fun N x => entryFee N (f N x)) := by
  have w := span_rate (BitYPrivate.class_scale_rate (X:=X))
  have d := ((Rate.c (X:=X) 200).left Rate.bits).add (Rate.c 600)
  exact ((r.add ((preCost_rate w).widen r.sign)).add (d.widen r.sign)).add
    ((Rate.c 200).widen r.sign)

theorem guard (h : Inside N L K) : Run N L (entryFee N K) := by
  intro fs ok cop bits ρ
  let w := room N
  let r := runEnv N L fs bits ρ
  let e := push (integer (disc N)) afterDisc r
  let a := modulus (moduli fs)
  let z := readyEnv N L fs bits ρ
  have d := BitYGuarded.disc (idx 5 (num N) (env:=r) rfl)
  have m := amount ok (idx 5 (pack fs) (env:=e) rfl)
  have s := cap_run (idx 7 (num N) (env:=z) rfl)
  have b := BitYPre.le_apply (idx 0 (num a) (env:=z) rfl) s
  have t : ∃ y, Within decision z y
      (K+BitYMetadata.rootFee (4*N).size+200*N.size+38*w+400) := by
    rw [inside_eq]
    have small : a.size ≤ w := ok.width
    by_cases le : a ≤ cap N
    · obtain ⟨y,r⟩ := h fs ok cop le bits ρ
      rw [decide_eq_true le] at b
      exact ⟨y,(Within.yes b r).mono (by omega)⟩
    · rw [decide_eq_false le] at b
      have fail : Within reject z (.pair .nil (.bits bits)) 20 :=
        (Within.app (.app .lam .literal .lam) (idx 2 (.bits bits) (env:=z) rfl)
          (Within.outer.left.mk .arg)).mono (by decide)
      exact ⟨_,(Within.no b fail).mono (by omega)⟩
  obtain ⟨y,t⟩ := t
  have k : Within afterDisc e y
      (K+preCost N w+45) := by
    rw [decision_eq]
    exact (Within.app .lam m t).mono (by unfold preCost; dsimp only [w]; omega)
  refine ⟨y,?_⟩
  rw [afterDisc_eq]
  exact (Within.app .lam d k).mono (by unfold entryFee; dsimp only [w]; omega)

end BitYCarried
#print axioms BitYCarried.guard
#print axioms BitYCarried.entryFee_rate
