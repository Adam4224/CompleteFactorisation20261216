module

public import BitTapeMixFlip
public import BitTapeQuotaEngine
public import BitTapeFairCylinder

@[expose] public section

/-! Draw one bit after admission and give the independent untouched
tail to exactly one of two physical quota engines. This does not test
admissibility inside the control. -/
noncomputable section
namespace BitTape.Mix
open Filter MeasureTheory
open BitTape.Compact (Stack)
open BitYCutoff (f)
open BitZPrice (index)
open BitZFair (law)
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 14000

variable (R D : Draw.Block Stack)

def select (b : Bool) := if b then Quota.engine R else Quota.engine D
def block := Draw.Mix.flip (Quota.engine R).block (Quota.engine D).block
def scale (N k : ℕ) := (Quota.engine R).scale N k + 2

theorem exec (N k : ℕ) (pos : 0<N) (b : Bool) (w : Stream) :
    (block R D).Exec (Compact.source N (index k N) (f k N))
      (Compact.output N ((select R D b).out N k w))
      (b::(select R D b).coins N k w) (scale R N k * 2^(1*(f k N).size)) := by
  have le : (Quota.engine R).scale N k * 2^(1*(f k N).size)+2 ≤
      scale R N k * 2^(1*(f k N).size) := by
    rw [scale,Nat.add_mul]
    have h : 1≤2^(1*(f k N).size) := Nat.pow_pos (by decide)
    omega
  cases b with
  | false =>
    exact (Draw.Mix.choose_no (P:=(Quota.engine R).block)
      ((Quota.engine D).exec N k pos w)).mono le
  | true =>
    exact (Draw.Mix.choose_yes (D:=(Quota.engine D).block)
      ((Quota.engine R).exec N k pos w)).mono le

def engine : Engine where
  gate := Engine.once
  block := block R D
  scale := scale R
  small := (Quota.engine R).small.add (.const 2)
  out N k w := (select R D (w 0)).out N k (Fair.drop 1 w)
  coins N k w := w 0 :: (select R D (w 0)).coins N k (Fair.drop 1 w)
  exec N k pos w := exec R D N k pos (w 0) (Fair.drop 1 w)
  reads N k pos w :=
    ⟨rfl,(Fair.covers_drop 1 0 w _).mp ((select R D (w 0)).reads N k pos (Fair.drop 1 w))⟩
  safe N k pos w := (select R D (w 0)).safe N k pos (Fair.drop 1 w)

theorem once : (engine R D).gate.depth=1 := rfl

theorem event (N k : ℕ) (b : Bool) (w : Stream) :
    w ∈ Fair.withTail 0 [b] ((select R D b).event N k) ↔
      w 0=b ∧ w ∈ (engine R D).event N k := by
  change ((w 0=b ∧ True) ∧ Fair.drop 1 w ∈ (select R D b).event N k) ↔
    w 0=b ∧ Fair.drop 1 w ∈ (select R D (w 0)).event N k
  rw [and_true]
  exact and_congr_right fun h=>by rw [h]

theorem mass {N : ℕ} (pos : 0<N) (k : ℕ) (b : Bool) :
    law.real (Fair.withTail 0 [b] ((select R D b).event N k)) =
      (select R D b).chance N k / 2 := by
  rw [Fair.withTail_zero _ ((select R D b).measurable pos k),List.length_singleton,pow_one,
    Engine.chance]
  ring

theorem side {N : ℕ} (pos : 0<N) (k : ℕ) (b : Bool) :
    (select R D b).chance N k / 2 ≤ (engine R D).chance N k := by
  rw [←mass R D pos k b]
  exact measureReal_mono (fun w hw => ((event R D N k b w).mp hw).2)

theorem route (k : ℕ) : ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false →
    (Quota.engine R).chance N k/2 ≤ (engine R D).chance N k ∧
    (Quota.engine D).chance N k/2 ≤ (engine R D).chance N k := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N pos
  intro _
  exact ⟨side R D pos k true,side R D pos k false⟩

end BitTape.Mix
#print axioms BitTape.Mix.engine
#print axioms BitTape.Mix.route
