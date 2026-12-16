module

public import BitYCarriedCoin

@[expose] public section

/-! After a true thinning coin, pay for the local choice arguments,
the successful CRT merge and the call into the physical filter. -/
noncomputable section
namespace BitYCarried
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx)
open BitYSeedBuild (put curry)
open BitYBackend (Rate Cost)
open KalaiBinaryClassCursor (Limits)
open KalaiClassLaw (disc cap)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll sizeProduct carriedWeight chooseAll)
open KalaiPhysicalFilter (CoprimeChain modulus LocalRoots joinAll)
open KalaiExactCoin (Execution execute)
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
variable {N K H : ℕ} {L : Limits} {a b c d e ρ x y t : T}

noncomputable def afterPick := chosen.right.left.right
noncomputable def filterStep := afterPick.right.left.right.right.right.right.right
noncomputable def pickCode := YPrograms.code.KalaiLocalRootCRT.chooseAll
noncomputable def pickBody := pickCode.right.right.right.right.right
noncomputable def filterCode := YPrograms.code.KalaiPhysicalFilter.execute
noncomputable def filterBody := filterCode.right.right.right

theorem pick_eq : pickCode = curry 5 pickBody := rfl
theorem filter_eq : filterCode = curry 3 filterBody := rfl

noncomputable def takeBits := T.app (.lam (.fst (.snd (index 0)))) (index 1)

theorem chosen_eq : chosen = .app (.lam afterPick)
    (.app (.app (.app (.app (.app pickCode (index 5)) (index 8))
      (.app moduliCode (index 10))) (index 2)) takeBits) := rfl

theorem filterStep_eq : filterStep = .app (.app (.app filterCode (index 7)) (index 6))
    (.app (.lam .arg) (.app (.app (.app (.app joinCode (index 7))
      (.app moduliCode (index 12))) (.literal .nil)) (index 0))) := rfl

noncomputable def pickEnv (N : ℕ) (L : Limits) (fs : List PrimePower) (t : T)
    (bits : List Bool) (ρ : T) :=
  put [integer (disc N),num L.blocks,vec (moduli fs),t,.bits bits] (curry 5 pickBody) ρ

def Pick (N : ℕ) (L : Limits) (P : Property N) (K : ℕ) :=
  ∀ fs, Fits (room N) fs → CoprimeChain (moduli fs) → modulus (moduli fs) ≤ cap N →
    ∀ cs t, RT (disc N) fs cs t → P fs cs t → ∀ bits ρ,
      let r := chooseAll L.blocks (moduli fs) cs bits
      ∃ x, Within pickBody (pickEnv N L fs t bits ρ) (.pair x (.bits r.2)) K ∧
        RO (RLocal (disc N) (moduli fs)) r.1 x

def Finish (N H : ℕ) :=
  ∀ fs, Fits (room N) fs → ∀ cop : CoprimeChain (moduli fs), modulus (moduli fs) ≤ cap N →
    ∀ rs ρ, let a := modulus (moduli fs)
            let r := joinAll (disc N) (moduli fs) cop rs
            ∃ y, Within filterBody (put [integer (disc N),num a,residue a r.val]
              (curry 3 filterBody) ρ) y H

theorem pick_none (tail : List Bool) (ρ : T) :
    Within afterPick (push (.pair .nil (.bits tail)) afterPick ρ)
      (.pair .nil (.bits tail)) 400 := by
  let z := push (.pair .nil (.bits tail)) afterPick ρ
  have v := within_eval% afterPick at z using []
  exact v.mono (by decide)

theorem pick_some {tail : List Bool}
    (h : Within filterStep (push x filterStep
      (push (.pair (.pair x .nil) (.bits tail)) afterPick ρ)) y H) :
    Within afterPick (push (.pair (.pair x .nil) (.bits tail)) afterPick ρ)
      (.pair y (.bits tail)) (H+400) := by
  let z := push (.pair (.pair x .nil) (.bits tail)) afterPick ρ
  have v := within_eval% afterPick at z using [h]
  exact v.mono (by omega)

def choiceFee (N K H : ℕ) :=
  K+H+room N*powerFee (room N)+combineCost (room N)+1100

theorem choice {P : Property N} (pick : Pick N L P K) (finish : Finish N H) :
    Choose N L P (choiceFee N K H) := by
  intro fs ok cop le bits ρ cs t eq rt ht tail o won
  let z := push .nil chosen (push (record o) afterExec (coinEnv N L fs bits ρ t))
  let r := chooseAll L.blocks (moduli fs) cs o.remaining
  obtain ⟨x,h,hx⟩ := pick fs ok cop le cs t rt ht o.remaining z
  have d := idx 5 (integer (disc N)) (env:=z) rfl
  have k := idx 8 (num L.blocks) (env:=z) rfl
  have v := moduli_run ok (idx 10 (pack fs) (env:=z) rfl)
  have b := idx 2 t (env:=z) rfl
  have s : Within takeBits z (.bits o.remaining) 10 :=
    Within.app .lam (idx 1 (record o) (env:=z) rfl) Within.arg.right.left
  have after : ∃ y, Within afterPick (push (.pair x (.bits r.2)) afterPick z)
      y (H+combineCost (room N)+650) := by
    change RO (RLocal (disc N) (moduli fs)) r.1 x at hx
    cases hr : r.1 with
    | none =>
      rw [hr] at hx
      change x = .nil at hx
      subst x
      exact ⟨_,(pick_none _ _).mono (by omega)⟩
    | some rs =>
      rw [hr] at hx
      obtain ⟨u,rfl,hu⟩ := hx
      let p := push (.pair (.pair u .nil) (.bits r.2)) afterPick z
      let e := push u filterStep p
      obtain ⟨y,f⟩ := finish fs ok cop le rs e
      have n := idx 7 (integer (disc N)) (env:=e) rfl
      have m := idx 6 (num (modulus (moduli fs))) (env:=e) rfl
      have j := combine ok cop hu n (idx 12 (pack fs) (env:=e) rfl) .literal (idx 0 u (env:=e) rfl)
      have q : Within filterStep e y (H+combineCost (room N)+200) := by
        rw [filterStep_eq,filter_eq]
        exact (Within.app (.app (.app .lam n .lam) m .lam)
          (.app .lam j .arg) f).mono (by omega)
      exact ⟨_,(pick_some q).mono (by omega)⟩
  obtain ⟨y,p⟩ := after
  refine ⟨y,?_⟩
  rw [chosen_eq,pick_eq]
  exact (Within.app .lam (.app (.app (.app (.app (.app .lam d .lam) k .lam) v .lam)
    b .lam) s h) p).mono (by unfold choiceFee; omega)

theorem choiceFee_rate {X : ℕ → Type} {f g : Cost X} {a : ℝ} (r : Rate a f) (s : Rate a g) :
    Rate a (fun N x => choiceFee N (f N x) (g N x)) := by
  have w := span_rate (BitYPrivate.class_scale_rate (X:=X))
  exact (((r.add s).add ((w.left (power_rate w)).widen r.sign)).add
    ((combineCost_rate w).widen r.sign)).add ((Rate.c 1100).widen r.sign)

end BitYCarried
#print axioms BitYCarried.choice
