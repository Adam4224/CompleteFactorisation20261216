module

public import BitYPrivateGateMounted
import all BitYPrivateTreeRun

@[expose] public section

/-! The two exponential charges of the concrete five-screen gate
match the numerical stage counts. All routing terms are polynomial. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre BitYFeasible
open BitCantorPaidTreeBound (potential)
open BitScreenArithmeticCutoffs (baseCutoff target)
open GuardedCantorRecognition (cutoff cutoffBits)
open FastEllipticSchedule (width trials)
open BitYArithmetic (powStepCost)
open private walk_width from BitYPrivateTreeRun

set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

def feeWidth (N y L : ℕ) : ℕ := fastWeight ⟨N,y,L,L⟩+N.size+2

private theorem fee_sum (z s : ℕ) : s*z+1000*z*s=1001*z*s := by ring

theorem native_fast_fee : ∃ e : ℕ, ∀ N y L,
    FastFee N y L (1001*(feeWidth N y L)^e*fastScale ⟨N,y,L,L⟩) := by
  obtain ⟨m,law⟩ := fast_node_bound
  let e := max m 2
  refine ⟨e,fun N y L b fit => ?_⟩
  let s : FastArgs := ⟨b,y,L,L⟩
  let Z := feeWidth N y L
  let S := fastScale ⟨N,y,L,L⟩
  change fastNodePrice s (nativeCap (width y+1))+walkWork b N+300≤1001*Z^e*S
  have bitFit := Nat.size_le_size fit
  have zPos : 1≤Z := by unfold Z feeWidth; omega
  have sPos : 1≤S := by apply Nat.succ_le_of_lt; unfold S fastScale; positivity
  have room : fastWeight s+2≤Z := by dsimp only [s,Z,feeWidth,fastWeight]; omega
  have scale : fastScale s≤S := by
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    unfold trials
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp only [s]; omega) _))
  have first : fastNodePrice s (nativeCap (width y+1))≤S*Z^e :=
    (law s).trans (Nat.mul_le_mul scale
      ((Nat.pow_le_pow_left room m).trans (Nat.pow_le_pow_right zPos (le_max_left m 2))))
  have forest : genusWidth y L N N≤Z := by dsimp only [Z,feeWidth,genusWidth,fastWeight]; omega
  have overhead : walkWork b N+300≤1000*Z^e := (walk_width N b N y L fit).trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left forest 2).trans (Nat.pow_le_pow_right zPos (le_max_right m 2))))
  have enlarge : 1000*Z^e≤1000*Z^e*S := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (1000*Z^e) sPos
  calc
    _ ≤ S*Z^e+1000*Z^e*S := by rw [Nat.add_assoc]; exact Nat.add_le_add first (overhead.trans enlarge)
    _ = _ := fee_sum _ _

theorem genus_scale_quote (y L : ℕ) (pos : 0<L) : genusScale y L ≤ 7*(LateInternalGatePrices.genus y*L) := by
  rw [←LateInternalGatePrices.genusExact]
  let z := cutoff y
  let T := SmallPart.trials (cutoffBits y) L
  change z+1+T*(z+4)≤7*(z*T)
  have zp : 1≤z := Nat.pow_pos (by decide)
  have tp : 1≤T := by apply Nat.succ_le_of_lt; unfold T SmallPart.trials; positivity
  have a : z+1≤2*z := by omega
  have b : z+4≤5*z := by omega
  have left : z+1≤2*z*T := a.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*z) tp)
  have right := Nat.mul_le_mul_left T b
  exact (Nat.add_le_add left right).trans_eq (by ring)

def stageFee (s : CutoffArgs) (a G F : ℕ) : ℕ :=
  G+gateExtra s.N a F+(s.width+2)^BitYSeed.exp cutoff_pair_fast+38*s.N.size+560

theorem gate_stage_cost (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ A e m : ℕ, ∀ s a (pos : 0<a) w ρ,
      let base := baseCutoff s.k s.N s.screen
      let y := target s.N s.screen
      let size := s.N.size
      Within countedGateBody (countedGateEnv s a w ρ)
        (reportTape (BitPrivatePaidScreen.gate rh grh s.k s.N s.screen a pos w))
        (stageFee s a (A*(genusWidth base size s.N a)^e*genusScale base size)
          (1001*(feeWidth s.N y size)^m*fastScale ⟨s.N,y,size,size⟩)) := by
  obtain ⟨A,e,g⟩ := genus_counted rh grh
  obtain ⟨m,f⟩ := native_fast_fee
  exact ⟨A,e,m,fun s a pos w ρ => counted_gate rh grh s pos w ρ (f s.N (target s.N s.screen) s.N.size)
    (g (baseCutoff s.k s.N s.screen) s.N.size s.N a pos w (.pair runGenus .nil))⟩

end BitYPrivate
