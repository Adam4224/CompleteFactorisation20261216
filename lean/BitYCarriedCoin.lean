module

public import BitYCarriedPrepared

@[expose] public section

/-! Charge both exact coin parameters on the actual prepared tuple.
The generated Boolean eliminator also evaluates the local draw on false. -/
noncomputable section
namespace BitYCarried
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx)
open BitYSeedBuild (put curry)
open BitYBackend (Rate Cost)
open KalaiBinaryClassCursor (Limits)
open KalaiClassLaw (disc cap)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll sizeProduct carriedWeight)
open KalaiPhysicalFilter (CoprimeChain modulus)
open KalaiExactCoin (Execution execute)
set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 34000
variable {N K H : ℕ} {L : Limits} {a b c d e ρ x y t : T}

noncomputable def afterExec := coinStep.right.left.right
noncomputable def chosen := afterExec.right.left.right.right.right
noncomputable def execCode := YPrograms.code.KalaiExactCoin.execute
noncomputable def execBody := execCode.right.right.right.right
theorem exec_eq : execCode = curry 4 execBody := rfl

noncomputable def source := T.app (.lam (.snd .arg)) (index 1)
noncomputable def above := T.app (.app (.app tableCode (index 3)) (.app moduliCode (index 8))) (index 0)
noncomputable def below := T.app (.app mulCode (.literal (num 4))) (.app totalCode (index 8))
theorem coin_body : coinStep = .app (.lam afterExec)
    (.app (.app (.app (.app execCode above) below) (index 6)) source) := rfl

def optionBit : Option Bool → T
  | none => .nil
  | some b => .pair (.bit b) .nil

def record (o : Execution) :=
  T.pair (optionBit o.value) (.pair (.bits o.remaining) (.pair (num o.charged) .nil))

theorem dispatch (o : Execution)
    (yes : o.value ≠ none → ∃ y, Within chosen
      (push .nil chosen (push (record o) afterExec ρ)) y H) :
    ∃ y, Within afterExec (push (record o) afterExec ρ) y (H+500) := by
  obtain ⟨o,tail,p⟩ := o
  cases o with
  | none =>
    let z := push (record ⟨none,tail,p⟩) afterExec ρ
    have v := within_eval% afterExec at z using []
    exact ⟨.pair .nil (.bits tail),v.mono (by omega)⟩
  | some b =>
    cases b with
    | false =>
      let z := push (record ⟨some false,tail,p⟩) afterExec ρ
      obtain ⟨y,h⟩ := yes (by simp)
      have v := within_eval% afterExec at z using [h]
      exact ⟨.pair .nil (.bits tail),v.mono (by omega)⟩
    | true =>
      let z := push (record ⟨some true,tail,p⟩) afterExec ρ
      obtain ⟨y,h⟩ := yes (by simp)
      have v := within_eval% afterExec at z using [h]
      exact ⟨y,v.mono (by omega)⟩

noncomputable def execEnv (s t blocks : ℕ) (bits : List Bool) (ρ : T) :=
  put [num s,num t,num blocks,.bits bits] (curry 4 execBody) ρ

def Exact (N : ℕ) (L : Limits) (K : ℕ) :=
  ∀ s t : ℕ, s.size ≤ room N → t.size ≤ 3+2*room N →
    ∀ bits ρ, Within execBody (execEnv s t L.blocks bits ρ)
      (record (execute s t L.blocks bits)) K

def Choose (N : ℕ) (L : Limits) (P : Property N) (H : ℕ) :=
  ∀ fs, Fits (room N) fs → CoprimeChain (moduli fs) → modulus (moduli fs) ≤ cap N →
    ∀ bits ρ cs t, (prepareAll (disc N) L.blocks L.trials fs bits).1 = some cs →
      RT (disc N) fs cs t → P fs cs t →
      let tail := (prepareAll (disc N) L.blocks L.trials fs bits).2
      let o := execute (sizeProduct (disc N) (moduli fs) cs) (4*carriedWeight fs) L.blocks tail
      o.value ≠ none → ∃ y, Within chosen
        (push .nil chosen (push (record o) afterExec (coinEnv N L fs bits ρ t))) y H

def coinFee (N K H : ℕ) := K+H+numeratorCost (room N)+denomCost (room N)+700

theorem coin {P : Property N} (exactCoin : Exact N L K) (choose : Choose N L P H) :
    Coin N L P (coinFee N K H) := by
  intro fs ok cop le bits ρ cs t eq rt ht
  let z := coinEnv N L fs bits ρ t
  let tail := (prepareAll (disc N) L.blocks L.trials fs bits).2
  let s := sizeProduct (disc N) (moduli fs) cs
  let d := 4*carriedWeight fs
  obtain ⟨a,b⟩ := coin_widths ok cs
  have r := exactCoin s d a b tail z
  have f := idx 8 (pack fs) (env:=z) rfl
  have n := numerator ok rt (idx 3 (integer (disc N)) (env:=z) rfl) f (idx 0 t (env:=z) rfl)
  have v := denominator ok f
  have k := idx 6 (num L.blocks) (env:=z) rfl
  have w : Within source z (.bits tail) 9 :=
    Within.app .lam (idx 1 (.pair (.pair t .nil) (.bits tail)) (env:=z) rfl) Within.arg.right
  obtain ⟨y,h⟩ := dispatch (ρ:=z) (execute s d L.blocks tail)
    (choose fs ok cop le bits ρ cs t eq rt ht)
  refine ⟨y,?_⟩
  rw [coin_body,exec_eq]
  exact (Within.app .lam (.app (.app (.app (.app .lam n .lam) v .lam) k .lam) w r) h).mono
    (by unfold coinFee; omega)

theorem coinFee_rate {X : ℕ → Type} {f g : Cost X} {a : ℝ} (r : Rate a f) (s : Rate a g) :
    Rate a (fun N x => coinFee N (f N x) (g N x)) := by
  have w := span_rate (BitYPrivate.class_scale_rate (X:=X))
  exact (((r.add s).add ((numeratorCost_rate w).widen r.sign)).add
    ((denomCost_rate w).widen r.sign)).add ((Rate.c 700).widen r.sign)

end BitYCarried
#print axioms BitYCarried.coin
