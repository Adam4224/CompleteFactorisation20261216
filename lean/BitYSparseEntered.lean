module

public import BitYSparseProfile

@[expose] public section

/-! The mixed solve on the actual private capture, turn to the pivot
queue and unread solve suffix. Both local word estimates are uniform
on their own entered calls. -/
namespace BitYSparse
open Filter Real IntegerInputScales
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw)
open BitPublicPivotDebit (SourceForm)
open BitPublicSparseReserve (pack markWidthWith)
open NativePhysicalPrepared (Returned)
open LateAuxiliarySchedule (base fieldDegree)
open FifthWindowCase (mainDegree)
open BitSparseResidentLayout (addressWidth reachedFrame)
open BitPublicPaidTerminal (numericalRows)
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def Small (f : ℕ→ℕ) := ∀ δ : ℝ, 0<δ → ∀ᶠ N : ℕ in atTop, (f N:ℝ) ≤ exp (δ*H N)

namespace Small
variable {f g : ℕ→ℕ}

theorem const (c : ℕ) : Small (fun _=>c) := by
  intro δ hp
  filter_upwards [constant_rate hp (by positivity : (0:ℝ)<c+1)] with N h
  exact (le_add_of_nonneg_right zero_le_one).trans h

theorem size : Small Nat.size := by
  intro δ hp
  filter_upwards [LateInternalOverhead.polynomial δ 1 hp (by norm_num) 1] with N h
  simp only [pow_one,one_mul] at h
  exact (le_add_of_nonneg_right zero_le_one).trans h

theorem add (hf : Small f) (hg : Small g) : Small (fun N=>f N+g N) := by
  intro δ hp
  filter_upwards [hf _ (half_pos hp),hg _ (half_pos hp),
    constant_rate (half_pos hp) (by norm_num : (0:ℝ)<2)] with N h k two
  rw [Nat.cast_add]
  apply (add_le_add h k).trans
  rw [←two_mul]
  apply (mul_le_mul_of_nonneg_right two (exp_pos _).le).trans_eq
  rw [←exp_add]; congr 1; ring

theorem mul (hf : Small f) (hg : Small g) : Small (fun N=>f N*g N) := by
  intro δ hp
  filter_upwards [hf _ (half_pos hp),hg _ (half_pos hp)] with N h k
  rw [Nat.cast_mul]
  apply (mul_le_mul h k (Nat.cast_nonneg _) (exp_pos _).le).trans_eq
  rw [←exp_add]; congr 1; ring

theorem pow (hf : Small f) (p : ℕ) : Small (fun N=>f N^p) := by
  induction p with
  | zero => simpa only [pow_zero] using const 1
  | succ p ih => simp only [pow_succ]; exact ih.mul hf

theorem mono (hf : Small f) (hg : ∀ᶠ N : ℕ in atTop,g N≤f N) : Small g := by
  intro δ hp
  filter_upwards [hf _ hp,hg] with N a b
  exact (Nat.cast_le.mpr b).trans a

theorem fields : Small (fun N=>field_bits N.size) := by
  have one := const 1
  have coeff := ((size.add one).mul ((size.add one).add one)).add one
  have probes := ((size.pow 8).mul (((((size.pow 7).pow 8).add one).add one).add one)).add one
  have a := ((size.add one).add (((size.pow 3).add one).add one)).add one
  exact (a.add ((((size.pow 8).add one).add ((probes.add coeff).add one)).add one)).add one

theorem row (h : Small f) : Small (fun N=>rowBits N.size (f N)) :=
  (size.mul ((((size.add (const 1)).add h).add (const 1)).add (const 1))).add (const 1)

theorem peak (h : Small f) : Small (fun N=>peakBound N.size (f N)) :=
  (fields.add ((h.add h.row).add (const 5))).add (const 3)

end Small

theorem entered_rate {k : ℕ} (late : 15≤k) {η : ℝ} (hp : 0<η) {w : ℕ→ℕ} (small : Small w) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (out : D.Probes) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
      (a : FieldSlot N.size→ProbeNumbers)
      (known : ∀i,a i=numbers (D.P i) (LateUniformProbeFamily.width N))
      (form : SourceForm D) (log : Returned (Raw (k:=k) (N:=N))) (ws : PivotData D) (tail : List Bool),
    Entered D rh grh a form log ws tail →
    PrivateBound D rh grh a (w N) → AuxiliaryBound D rh grh a form (w N) →
    let F := BitPublicResidentField.family D out a known
    let q := BitFlagMountedCall.build 0 F (numericalRows k N log) (pack D ws)
    let j := markWidthWith k N n m a
    let A := addressWidth (reachedFrame q.1.2 j)
    ((q.2+(A+1)*(BitSparsePaidMounted.solve q.1.2 j tail).work:ℕ):ℝ) ≤ exp ((2*base k+η)*H N) := by
  have hb : 0≤base k := (by norm_num : (0:ℝ)≤95/100).trans (LateAuxiliarySchedule.baseRange
    (by omega : 12≤k)).1
  obtain ⟨ξ,xp,rate⟩ := actual_rate hb hp 3 1
  have part : 0<η/32 := by positivity
  filter_upwards [rate, row_quota late part, field_price late, small.peak ξ xp,
    ((Small.const 1).add small.row) _ part] with N solve quota fields peak width
  intro inst n m dn dm D out rh grh a known form log ws tail seen p q
  obtain ⟨length,volume⟩ := profile D out rh grh a known form log ws tail seen (w N) p q
    (fields n m dn dm D out)
  obtain ⟨rows,mark⟩ := quota n m dn dm D out
  have mark' : markWidthWith k N n m a ≤ 3*(N.size+1)^1 := by
    have := mark a known
    rw [pow_one]; omega
  apply solve _ _ _ _ _ _ ((Nat.cast_le.mpr volume).trans peak) mark'
  apply (Nat.cast_le.mpr length).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul rows width (Nat.cast_nonneg _) (exp_pos _).le).trans_eq
  rw [←exp_add]; congr 1; ring

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.entered_rate
