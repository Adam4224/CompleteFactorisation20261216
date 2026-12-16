module

public import BitYPreAddGate
public import BitYPreReduce
public import BitYPreCantorPrice
public import BitYUniform

@[expose] public section

/-! Link the bounded genus-two addition tree and retain the generated
definition outside its proved width domain. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost BitYFeasible GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseStep (Pair addPoint)

set_option maxRecDepth 12000

def writePoint (p : T) : T := .mk (.fst p) (.mk (.fst (.snd p)) (.literal .nil))

def writeAddInput : T :=
  .mk (index 3) (.mk (index 2) (.mk (writePoint (index 1)) (writePoint (index 0))))

theorem write_point_counted {A ρ aTree : T} {n j : ℕ} {a : Pair n}
    (ha : Within A ρ aTree j) (ar : PairRel n a aTree) :
    Within (writePoint A) ρ (pointTree a) (j+j+6) := by
  have xu : Within (.fst A) ρ (denseTree a.u) (j+1) := dense_eq ar.1 ▸ ha.fst
  have xv : Within (.fst (.snd A)) ρ (denseTree a.v) (j+2) := dense_eq ar.2.1 ▸ ha.snd.fst
  exact (Within.mk xu (Within.mk xv Within.literal)).mono (by omega)

noncomputable def slowAdd : T :=
  .app (.app (.app (.app YPrograms.code.BitCantorDenseStep.addPoint (index 3)) (index 2)) (index 1)) (index 0)

noncomputable def curveAddBody : T :=
  .branch addGate slowAdd (.app (.lam (BitYSeed.body genus_add_fast)) writeAddInput)

noncomputable def curveAddCode : T := .lam (.lam (.lam (.lam curveAddBody)))

noncomputable def curveAddPrice (n : ℕ) : ℕ := (n.size+2)^BitYSeed.exp genus_add_fast+310

abbrev addFrame (x body ρ : T) : T := .pair x (.pair body ρ)

noncomputable def addEnv (n : ℕ) (f a b ρ : T) : T :=
  addFrame b curveAddBody (addFrame a (.lam curveAddBody) (addFrame f (.lam (.lam curveAddBody))
    (addFrame (num n) (.lam (.lam (.lam curveAddBody))) ρ)))

def allowedAddInput {n : ℕ} {f : Dense (ZMod n)} {a b : Pair n} (h : smallAdd f a b) : AddInput :=
  ⟨n,h.1,f,a,b,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem curve_add_body {n : ℕ} {f : Dense (ZMod n)} {a b : Pair n} {fTree aTree bTree ρ : T}
    (fr : RL (RZ n) f fTree) (ar : PairRel n a aTree) (br : PairRel n b bTree) (h : smallAdd f a b) :
    Within curveAddBody (addEnv n fTree aTree bTree ρ)
      (resultTree pointTree (addPoint f a b)) (curveAddPrice n) := by
  let env := addEnv n fTree aTree bTree ρ
  let s := allowedAddInput h
  have nRep : Within (index 3) env (num n) 8 := indexed 3 rfl
  have fRep : Within (index 2) env fTree 6 := indexed 2 rfl
  have aRep : Within (index 1) env aTree 4 := indexed 1 rfl
  have bRep : Within (index 0) env bTree 2 := indexed 0 rfl
  have tested := gate_counted nRep fRep aRep bRep fr ar br
  rw [decide_eq_true h] at tested
  have inF : Within (index 2) env (denseTree f) 6 := dense_eq fr ▸ fRep
  have packed : Within writeAddInput env s.tree 41 :=
    Within.mk nRep (Within.mk inF (Within.mk (write_point_counted aRep ar) (write_point_counted bRep br)))
  have worked := BitYSeed.priced genus_add_fast s
  refine (Within.yes tested (Within.app Within.lam packed (worked _))).mono ?_
  unfold curveAddPrice
  change 240+(1+41+(n.size+2)^BitYSeed.exp genus_add_fast+1)+1 ≤ _
  omega

theorem curve_add_rule (ρ : T) : Realizes AddRel (@addPoint) curveAddCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro f fTree fr
  apply Realizes.lam
  intro a aTree ar
  apply Realizes.lam
  intro b bTree br
  let env := addEnv n fTree aTree bTree ρ
  by_cases fit : smallAdd f a b
  · exact ⟨_,(curve_add_body fr ar br fit (ρ := ρ)).value,result_tree_repr _⟩
  · have nRep : Within (index 3) env (num n) 8 := indexed 3 rfl
    have fRep : Within (index 2) env fTree 6 := indexed 2 rfl
    have aRep : Within (index 1) env aTree 4 := indexed 1 rfl
    have bRep : Within (index 0) env bTree 2 := indexed 0 rfl
    have test := gate_counted nRep fRep aRep bRep fr ar br
    rw [decide_eq_false fit] at test
    have orig : Realizes AddRel (@addPoint) YPrograms.code.BitCantorDenseStep.addPoint env :=
      YPrograms.correct.BitCantorDenseStep.addPoint env
    have spec := (((orig.app ⟨_,nRep.value,rfl⟩).app ⟨_,fRep.value,fr⟩).app ⟨_,aRep.value,ar⟩).app
      ⟨_,bRep.value,br⟩
    obtain ⟨y,run,repr⟩ := spec
    exact ⟨y,.no test.value run,repr⟩

theorem curve_approach {n : ℕ} {f : Dense (ZMod n)} {fTree : T} {well : Pair n → Prop}
    (pos : 1<n) (fSize : f.length≤7) (fr : RL (RZ n) f fTree)
    (fit : ∀ a, well a → a.u.length≤3 ∧ a.v.length≤2) :
    AddPointPriced curveAddCode n f fTree well 8 (curveAddPrice n+1) := by
  intro ρ
  let cap := addFrame fTree (.lam (.lam curveAddBody)) (addFrame (num n) (.lam (.lam (.lam curveAddBody))) ρ)
  let op := T.pair (.lam curveAddBody) cap
  have prepared : Within (.app (.app curveAddCode (.literal (num n))) (.literal fTree)) ρ op 8 :=
    (Within.app (Within.app Within.lam Within.literal Within.lam) Within.literal Within.lam).mono (by decide)
  refine ⟨op,prepared,?_⟩
  intro a b av bv ar br ha hb
  let next := T.pair curveAddBody (addFrame av (.lam curveAddBody) cap)
  have a₀ : Call op av next 1 := Call.body Within.lam
  have bounds : smallAdd f a b := ⟨pos,fSize,(fit a ha).1,(fit a ha).2,(fit b hb).1,(fit b hb).2⟩
  have b₀ : Call next bv (resultTree pointTree (addPoint f a b)) (curveAddPrice n) :=
    Call.body (curve_add_body fr ar br bounds (ρ := ρ))
  exact ⟨next,_,1,_,a₀,b₀,by omega,result_tree_repr _⟩

noncomputable def pricedScalarCode : T := scalarCode curveAddCode

theorem priced_scalar_rule (ρ : T) :
    Realizes ScalarRel (@BitCantorDenseScalar.power) pricedScalarCode ρ :=
  scalar_rule_for curve_add_rule ρ

end BitYPre
