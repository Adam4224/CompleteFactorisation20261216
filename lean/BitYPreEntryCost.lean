module

public import BitYPreEntryCode
public import BitYPreNodePrice
public import BitYPreEnvelope
public import BitYPreRate

@[expose] public section

/-! The fixed preliminary phase agrees with the exact source. Its
actual interpreter visits fit the established preliminary schedule. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost BitYFeasible Filter
open BitCantorPaidTreeBound (potential)
open GuardedCantorRecognition (cutoff cutoffBits)
open PrintedSmallFactorPreliminary (stageUnits wordBits)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem extra_small :
    Small Nat.size (fun N => walkWork N N+300+
      ((N.size+2)^BitYSeed.exp pre_schedule_fast+powerSearchCost N.size+reportCost N+300)) := by
  have w : Small Nat.size Nat.size := Small.scale
  have walk : Small Nat.size (fun N => walkWork N N+300) :=
    ((((w.mul (((Small.const 159).mul w).add (.const 192))).add ((Small.const 100).mul w)).add
      ((Small.const 100).mul w)).add (.const 700)).add (.const 300)
  have setup := ((w.add (.const 2)).pow (BitYSeed.exp pre_schedule_fast))
  exact walk.add (((setup.add (powerSearch_small w)).add (report_small_fee w)).add (.const 300))

theorem preliminary_receipt_polynomial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ A e : ℕ, ∀ N (pos : 0<N) k w,
      Within preliminaryCode (BitYPhase.root preliminaryCode N k w)
        (BitYPhase.receipt (BitDirectJoinedPaidAttempt.pre rh grh N pos w))
        (A*(1+N.size)^e*(1+stageUnits N+wordBits N)) := by
  obtain ⟨m,localBound⟩ := node_polynomial
  obtain ⟨r,reserve⟩ := extra_small
  let e := max m r+1
  refine ⟨(14*6^m+2)*2^e,e,fun N pos k w => ?_⟩
  let y := BitDirectJoinedPaidAttempt.cutoff N
  let z := cutoff y
  let d := SmallPart.trials (cutoffBits y) N.size
  let b := N.size+2
  let F := nodeScale z d*(6^m*b^m)+b^r
  let boot := (N.size+2)^BitYSeed.exp pre_schedule_fast+powerSearchCost N.size+reportCost N+300
  have meter : walkWork N N+300+boot≤b^r := reserve N
  have bootLe : boot≤b^r := by omega
  have room (a : ℕ) (le : a≤N) : a.size+z.size+d.size+2 ≤ 6*b := by
    have s := Nat.size_le_size le
    have tz := stage_width pos
    have td := preliminary_trial_width pos
    dsimp only [z,d,y,b]
    omega
  have costs (a : ℕ) (le : a≤N) : nodePrice a z d+walkWork a N+300≤F := by
    have depth : walkWork a N ≤ walkWork N N := by
      have h := Nat.size_le_size le
      unfold walkWork
      gcongr
    have cpu := Nat.mul_le_mul_left (nodeScale z d) (Nat.pow_le_pow_left (room a le) m)
    rw [Nat.mul_pow] at cpu
    have lim := (localBound a z d).trans cpu
    unfold F
    omega
  have charged := preliminary_counted (F := F) rh grh pos k w costs
  have visits : Within preliminaryCode (BitYPhase.root preliminaryCode N k w)
      (BitYPhase.receipt (BitDirectJoinedPaidAttempt.pre rh grh N pos w)) (potential N*F+boot) := by
    simpa only [boot,Nat.add_assoc] using charged
  have ds : d=PrintedSmallFactorPreliminary.trials N := by
    dsimp only [d,y]
    rw [BitDirectJoinedPaidAttempt.cutoff_eq pos]
    rfl
  have stages : potential N*nodeScale z d ≤ 14*stageUnits N := by
    have cap := Nat.mul_le_mul_right (nodeScale z d) (potential_size N)
    rw [nodeScale,ds] at cap ⊢
    exact cap.trans (stage_node_envelope pos)
  have overhead : potential N*b^r+boot≤2*b^e := by
    have fit : potential N+1≤2*b := by
      have := potential_size N
      unfold b
      omega
    have ex : r+1≤e := Nat.succ_le_succ (le_max_right _ _)
    have q : 1≤b := by unfold b; omega
    calc
      _ ≤ (potential N+1)*b^r := by
        rw [Nat.add_mul,Nat.one_mul]
        exact Nat.add_le_add_left bootLe _
      _ ≤ (2*b)*b^r := Nat.mul_le_mul_right _ fit
      _ = 2*b^(r+1) := by rw [pow_succ',Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right q ex)
  have expo : b^m≤b^e := Nat.pow_le_pow_right (by unfold b; omega) ((le_max_left m r).trans (Nat.le_succ _))
  have pay : potential N*(nodeScale z d*(6^m*b^m)) ≤ (14*6^m)*b^e*stageUnits N := calc
    _ = (potential N*nodeScale z d)*(6^m*b^m) := by ring
    _ ≤ (14*stageUnits N)*(6^m*b^e) := Nat.mul_le_mul stages (Nat.mul_le_mul_left _ expo)
    _ = _ := by ring
  have allowance : potential N*F+boot ≤ (14*6^m+2)*b^e*(1+stageUnits N+wordBits N) := by
    unfold F
    rw [Nat.mul_add]
    let s := 1+stageUnits N+wordBits N
    have left : (14*6^m)*b^e*stageUnits N ≤ (14*6^m)*b^e*s :=
      Nat.mul_le_mul_left _ (by unfold s; omega)
    have right : 2*b^e≤2*b^e*s := by
      have nonzero : 1 ≤ s := by unfold s; omega
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*b^e) nonzero
    calc
      _ ≤ (14*6^m)*b^e*stageUnits N+2*b^e := by rw [Nat.add_assoc]; exact Nat.add_le_add pay overhead
      _ ≤ (14*6^m)*b^e*s+2*b^e*s := Nat.add_le_add left right
      _ = _ := by change _ = (14*6^m+2)*b^e*s; ring
  have adjust : b^e≤2^e*(1+N.size)^e := by
    rw [← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    unfold b
    omega
  exact visits.mono (allowance.trans (calc
    _ ≤ (14*6^m+2)*(2^e*(1+N.size)^e)*(1+stageUnits N+wordBits N) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ adjust)
    _ = _ := by ring))

theorem preliminary_runs (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    BitYPhase.First preliminaryCode rh grh := by
  obtain ⟨A,e,law⟩ := preliminary_receipt_polynomial rh grh
  intro N pos k w
  exact (law N pos k w).value

theorem preliminary_polynomial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ A e : ℕ, ∀ N, 0<N → ∀ k w,
      BitYPhase.time preliminaryCode N k w ≤ A*(1+N.size)^e*(1+stageUnits N+wordBits N) := by
  obtain ⟨A,e,law⟩ := preliminary_receipt_polynomial rh grh
  exact ⟨A,e,fun N pos k w => BitYVisits.visits_le (law N pos k w)⟩

theorem preliminary_initialCost (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ}
    (late : 15≤k) : BitYPhase.InitialCost preliminaryCode k := by
  obtain ⟨A,e,law⟩ := preliminary_polynomial rh grh
  apply initial_of_finite (A := A) (m := e) late
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N pos
  exact fun _ w => law N pos k w

end BitYPre

#print axioms BitYPre.preliminary_runs
#print axioms BitYPre.preliminary_initialCost
