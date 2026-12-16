module

public import BitYSlotDraw
public import BitYSlotInduction
public import BitYPrivateCaptureData

@[expose] public section

/-! Discharge the two slot alternatives once the chronological arithmetic
is paid. Screen work is required solely for an actual accepted row. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
open BitYPrivate (rowTree pairCodeTree)
open PrivateChronological (Row Slot)
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct (PairCode)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 9400000
variable {N n C K : ℕ} {d g a p e cap b c f w u t : T}

def outcome : Slot N → T
  | .factor j => recoded 0 (num j)
  | .accepted r => recoded 1 (rowTree r)

noncomputable def entry (d g a p e cap : T) (n : ℕ) (b c f w u t : T) :=
  after (reached live d g a p e cap n b c f) w u t

theorem action (s : Slot N)
    (op : Within operation (entry d g a p e cap n b c f w u t) (outcome s) C)
    (done : ∀ j, s=.factor j → Finish f (factored (num j) b) t K)
    (run : ∀ r, s=.accepted r → ∃ v, Within screenBody
        (push (rowTree r) screenBody (entry d g a p e cap n b c f w u t)) v K) :
    ∃ v, Within participate (entry d g a p e cap n b c f w u t) v (C+K+650) := by
  rw [present]
  cases s with
  | factor j =>
    let q := push (num j) found (entry d g a p e cap n b c f w u t)
    exact on_factor op (idx 5 f (env:=q) rfl) (idx 7 b (env:=q) rfl)
      (idx 2 (.pair (.pair u .nil) t) (env:=q) rfl) (done j rfl) screenBody
  | accepted r =>
    obtain ⟨v,h⟩ := run r rfl
    exact ⟨v,(on_row op h).mono (by omega)⟩
noncomputable def body := YPrograms.code.PrivateChronological.stepCore.right.right.right.right
noncomputable def wrapper :=
  ((((YPrograms.code.PrivateChronological.stepCore.app (index 2)).app
    (YPrograms.code.KalaiClassLaw.disc.app (index 2))).app (index 1)).app (index 0))

theorem core_shape : YPrograms.code.PrivateChronological.stepCore = curry 4 body := rfl

noncomputable def wrapped (ρ : T) (N : ℕ) (x y : T) :=
  put [num N,x,y] (curry 3 wrapper) ρ

noncomputable def inside (ρ : T) (N : ℕ) (x y : T) :=
  put [num N,integer (KalaiClassLaw.disc N),x,y] (curry 4 body) (wrapped ρ N x y)

open BitYGuarded (discFee)
variable {ρ v x : T}

theorem computed (hn : Within (index 35) ρ (num N) 72)
    (hp : Within (index 13) ρ p 28) (hu : Within (index 0) ρ u 2)
    (h : Within body (inside ρ N p (BitYGuarded.pairOf u)) v K) :
    Within operation ρ v (K+discFee N+discFee N+400) := by
  let z := BitYGuarded.pairOf u
  let r := wrapped ρ N p z
  have y := BitYGuarded.convert hn hu
  have n := idx 2 (num N) (env:=r) rfl
  have i := idx 1 p (env:=r) rfl
  have j := idx 0 z (env:=r) rfl
  have q : Within wrapper r v (K+discFee N+80) := by
    unfold wrapper
    rw [core_shape]
    exact (Within.app (.app (.app (.app .lam n .lam) (BitYGuarded.disc n) .lam) i .lam) j h).mono (by omega)
  exact (Within.app (.app (.app .lam hn .lam) hp .lam) y q).mono (by omega)
end
end BitYSlotControl
#print axioms BitYSlotControl.action
#print axioms BitYSlotControl.computed
