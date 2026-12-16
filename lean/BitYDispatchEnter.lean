module

public import BitYPreAuto
public import BitYGuardAdapter
public import BitYPhase

@[expose] public section

/-! Charge the two actual degree searches and the subtractions by two
before passing control to the supplied seed and setup code. -/
namespace BitYDispatch
open BitXCode BitYCost BitYSeed BitYFeasible
open BitSeedSelection.IntegerSchedule
open BitXHeap (Word)
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000

def call (p K U W A B : T) : T :=
  .app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app p K) U)
    (.literal .nil)) (.literal .nil)) (.literal .nil)) (.literal .nil)) W) A) B)
      (.literal .nil)) (.literal .nil)

def AtDegrees (p : T) (k N : ℕ) (w : Word) (y : T) (n : ℕ) :=
  ∀ {K U W A B ρ : T} {i j l r s : ℕ},
    Within K ρ (num k) i → Within U ρ (num N) j → Within W ρ (.bits w) l →
    Within A ρ (num (mainDegree N-2)) r → Within B ρ (num (auxiliaryDegree k N-2)) s →
    Within (call p K U W A B) ρ y (i+j+l+r+s+n)

def subTwo (t : T) := T.app (.app subCode t) (.literal (num 2))

theorem takeTwo {t ρ : T} {m i : ℕ} (h : Within t ρ (num m) i) :
    Within (subTwo t) ρ (num (m-2)) (i+15*m.size+281) := by
  obtain ⟨_,le,e⟩ := h
  have v := BitYArithmetic.sub_counted e (BitXHeap.Tree.Counted.literal (v:=num 2))
  have : (2:ℕ).size = 2 := by decide
  exact Within.mono v (by omega)

def enter (p : T) : T :=
  let k := BitXCode.index 6
  let N := BitXCode.index 5
  let m := subTwo (.app (unary fast_mainDegree) N)
  let a := subTwo (.app (.app (binary fast_auxiliaryDegree) k) N)
  .lam (.lam (.lam (.lam (.lam (.lam (.lam (call p k N (BitXCode.index 0) m a)))))))

def next (p K U W : T) :=
  T.app (.app (.app (.app (.app (.app (.app (enter p) K) U)
    (.literal .nil)) (.literal .nil)) (.literal .nil)) (.literal .nil)) W

def setup (k N : ℕ) :=
  (N.size+2)^BitYSeed.exp fast_mainDegree +
  (k+N.size+2)^BitYSeed.exp fast_auxiliaryDegree +
  15*(mainDegree N).size + 15*(auxiliaryDegree k N).size + 800

theorem small_setup (k : ℕ) : Small Nat.size (setup k) := by
  have z := (main natural).width
  have t := (aux (Num.const k) (.const k) natural).width
  have n : Small Nat.size Nat.size := Small.scale
  have a := (n.add (.const 2)).pow (BitYSeed.exp fast_mainDegree)
  have b := (((Small.const k).add n).add (.const 2)).pow (BitYSeed.exp fast_auxiliaryDegree)
  exact ((((a.add b).add ((Small.const 15).mul z)).add ((Small.const 15).mul t))).add (.const 800)

variable {p y : T} {k N n : ℕ} {w : Word}

theorem enter_count (h : AtDegrees p k N w y n)
    {K U W ρ : T} {i j l : ℕ}
    (hk : Within K ρ (num k) i) (hn : Within U ρ (num N) j) (hw : Within W ρ (.bits w) l) :
    Within (next p K U W) ρ y (i+j+l+setup k N+n) := by
  unfold AtDegrees at h
  have step := within_eval% (next p K U W) at ρ using
    [hk,hn,hw,h,@takeTwo,unary_count fast_mainDegree,binary_count fast_auxiliaryDegree]
  exact step.mono (by unfold setup; omega)

end
end BitYDispatch
set_option linter.hashCommand false in
#print axioms BitYDispatch.enter_count
