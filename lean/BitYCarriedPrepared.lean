module

public import BitYCarriedGuard

@[expose] public section

/-! Exact handoff through local table preparation. An arbitrary invariant P
can carry selector costs for subsequent invocations of the prepared closures. -/
noncomputable section
namespace BitYCarried
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx)
open BitYSeedBuild (put curry)
open BitYBackend (Rate Cost)
open KalaiBinaryClassCursor (Limits)
open KalaiClassLaw (disc cap)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiPhysicalFilter (CoprimeChain modulus)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
variable {N K H : ℕ} {L : Limits} {a b c d e ρ x y t : T}

noncomputable def afterPrep := inside.right.left.right
noncomputable def coinStep := afterPrep.right.right.right
noncomputable def prepCode := YPrograms.code.KalaiLocalRootCRT.prepareAll
noncomputable def prepBody := prepCode.right.right.right.right.right
theorem prep_eq : prepCode = curry 5 prepBody := rfl

theorem inside_body : inside = .app (.lam afterPrep) (.app (.app (.app (.app (.app
    prepCode (index 1)) (index 4)) (index 3)) (index 6)) (index 2)) := rfl

abbrev Property (N : ℕ) :=
  ∀ fs : List PrimePower, Tables (disc N) (moduli fs) → T → Prop

noncomputable def prepEnv (N : ℕ) (L : Limits) (fs : List PrimePower)
    (bits : List Bool) (ρ : T) :=
  put [integer (disc N),num L.blocks,num L.trials,pack fs,.bits bits]
    (curry 5 prepBody) (readyEnv N L fs bits ρ)

abbrev Prepared (N : ℕ) (P : Property N) (fs : List PrimePower) :
    Rel (Tables (disc N) (moduli fs)) :=
  fun cs t => RT (disc N) fs cs t ∧ P fs cs t

def Prep (N : ℕ) (L : Limits) (P : Property N) (K : ℕ) :=
  ∀ fs, Fits (room N) fs → CoprimeChain (moduli fs) → modulus (moduli fs) ≤ cap N →
    ∀ bits ρ, let r := prepareAll (disc N) L.blocks L.trials fs bits
               ∃ x, Within prepBody (prepEnv N L fs bits ρ) (.pair x (.bits r.2)) K ∧
                 RO (Prepared N P fs) r.1 x

noncomputable def coinEnv (N : ℕ) (L : Limits) (fs : List PrimePower)
    (bits : List Bool) (ρ t : T) :=
  let r := prepareAll (disc N) L.blocks L.trials fs bits
  push t coinStep (push (.pair (.pair t .nil) (.bits r.2)) afterPrep (readyEnv N L fs bits ρ))

def Coin (N : ℕ) (L : Limits) (P : Property N) (H : ℕ) :=
  ∀ fs, Fits (room N) fs → CoprimeChain (moduli fs) → modulus (moduli fs) ≤ cap N →
    ∀ bits ρ cs t, (prepareAll (disc N) L.blocks L.trials fs bits).1 = some cs →
      RT (disc N) fs cs t → P fs cs t →
      ∃ y, Within coinStep (coinEnv N L fs bits ρ t) y H

theorem short (bits : List Bool) (ρ : T) :
    Within afterPrep (push (.pair .nil (.bits bits)) afterPrep ρ)
      (.pair .nil (.bits bits)) 300 := by
  let z := push (.pair .nil (.bits bits)) afterPrep ρ
  have v := within_eval% afterPrep at z using []
  exact v.mono (by decide)

theorem success {tail : List Bool}
    (h : Within coinStep (push t coinStep
      (push (.pair (.pair t .nil) (.bits tail)) afterPrep ρ)) y H) :
    Within afterPrep (push (.pair (.pair t .nil) (.bits tail)) afterPrep ρ) y (H+300) := by
  let z := push (.pair (.pair t .nil) (.bits tail)) afterPrep ρ
  have v := within_eval% afterPrep at z using [h]
  exact v.mono (by omega)

def insideFee (K H : ℕ) := K+H+450

theorem prepared {P : Property N} (prep : Prep N L P K) (coin : Coin N L P H) :
    Inside N L (insideFee K H) := by
  intro fs ok cop le bits ρ
  let r := prepareAll (disc N) L.blocks L.trials fs bits
  let z := readyEnv N L fs bits ρ
  obtain ⟨x,h,hx⟩ := prep fs ok cop le bits ρ
  have d := idx 1 (integer (disc N)) (env:=z) rfl
  have b := idx 4 (num L.blocks) (env:=z) rfl
  have t := idx 3 (num L.trials) (env:=z) rfl
  have f := idx 6 (pack fs) (env:=z) rfl
  have a := idx 2 (.bits bits) (env:=z) rfl
  have after : ∃ y, Within afterPrep (push (.pair x (.bits r.2)) afterPrep z) y (H+300) := by
    change RO (Prepared N P fs) r.1 x at hx
    cases hr : r.1 with
    | none =>
      rw [hr] at hx
      change x = .nil at hx
      subst x
      exact ⟨_,(short _ _).mono (by omega)⟩
    | some cs =>
      rw [hr] at hx
      obtain ⟨u,rfl,hu,hp⟩ := hx
      obtain ⟨y,p⟩ := coin fs ok cop le bits ρ cs u hr hu hp
      exact ⟨y,success p⟩
  obtain ⟨y,p⟩ := after
  refine ⟨y,?_⟩
  rw [inside_body,prep_eq]
  exact (Within.app .lam (.app (.app (.app (.app (.app .lam d .lam) b .lam) t .lam)
    f .lam) a h) p).mono (by unfold insideFee; omega)

theorem insideFee_rate {X : ℕ → Type} {f g : Cost X} {a : ℝ} (r : Rate a f) (s : Rate a g) :
    Rate a (fun N x => insideFee (f N x) (g N x)) :=
  (r.add s).add ((Rate.c 450).widen r.sign)

end BitYCarried
#print axioms BitYCarried.prepared
