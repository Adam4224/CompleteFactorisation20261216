module

public import BitYFlagBundle

@[expose] public section

/-! A curried family constructor for the public reader. No proof data,
clock or scan bound is inspected at run time. -/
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

open BitYProbeCount (access)
variable [NeZero N] {D : Data k N n m} {out : D.Probes}
  {a : FieldSlot N.size→ProbeNumbers} {known : ∀ i,a i=numbers (D.P i) (width N)}

open BitYProbeCount (lambdas)

noncomputable def bindBody : T :=
  let save := fun p=>T.mk (.literal p) .arg
  .mk (save levelBody) (.mk (save proposalBody) (.mk (save badBody)
    (.mk (save countBody) (.mk (.fst (.snd (.snd .arg))) (.literal .nil)))))

noncomputable def familyBody : T :=
  .app (.lam bindBody) (.mk (.mk (index 6) (index 5))
    (.mk (index 3) (.mk (index 2) (index 1))))

noncomputable def familyCode := lambdas 9 familyBody
noncomputable def familyFrame (k N n m : ℕ) (d u b ρ : T) :=
  let p := familyBody
  push .nil p (push b (lambdas 1 p) (push u (lambdas 2 p) (push d (lambdas 3 p)
    (push .nil (lambdas 4 p) (push (num m) (lambdas 5 p) (push (num n) (lambdas 6 p)
      (push (num N) (lambdas 7 p) (push (num k) (lambdas 8 p) ρ))))))))

theorem bound_family (k N n m : ℕ) (d u b ρ : T) :
    Within familyBody (familyFrame k N n m d u b ρ) (bundle n m d u b) 100 := by
  let env := familyFrame k N n m d u b ρ
  have input := ((idx 6 (num n) (env:=env) rfl).mk (idx 5 (num m) (env:=env) rfl)).mk
    ((idx 3 d (env:=env) rfl).mk ((idx 2 u (env:=env) rfl).mk (idx 1 b (env:=env) rfl)))
  have v : Within .arg (push (capture n m d u b) bindBody env) (capture n m d u b) 2 := .arg
  have save (p : T) := (Within.literal (y:=p)).mk v
  exact (Within.app .lam input ((save levelBody).mk ((save proposalBody).mk
    ((save badBody).mk ((save countBody).mk (v.right.right.left.mk .literal)))))).mono (by decide)

theorem family_rule (ρ : T) : Realizes SourceRel (@family) familyCode ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro inst _ rfl
  apply Realizes.lam
  intro D d hd
  apply Realizes.lam
  intro out u hu
  apply Realizes.lam
  intro a b hb
  apply Realizes.lam
  rintro known _ rfl
  exact ⟨_,(bound_family k N n m d u b ρ).value,bundle_exact known hd hu hb⟩

noncomputable def formFamily (K N U V D O A : T) :=
  T.app (.app (.app (.app (.app (.app (.app (.app (.app familyCode K) N) U) V) (.literal .nil))
    D) O) A) (.literal .nil)

theorem family_counted {k N n m i j l h g z w : ℕ} {R S U V D O A ρ : T}
    (hk : Within R ρ (num k) i) (hN : Within S ρ (num N) j)
    (hn : Within U ρ (num n) l) (hm : Within V ρ (num m) h)
    (hd : Within D ρ d g) (hu : Within O ρ u z) (hb : Within A ρ b w) :
    Within (formFamily R S U V D O A) ρ (bundle n m d u b) (i+j+l+h+g+z+w+120) :=
  (Within.app (.app (.app (.app (.app (.app (.app (.app (.app .lam hk .lam)
    hN .lam) hn .lam) hm .lam) .literal .lam) hd .lam) hu .lam) hb .lam) .literal
    (bound_family k N n m d u b ρ)).mono (by omega)

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.family_rule
