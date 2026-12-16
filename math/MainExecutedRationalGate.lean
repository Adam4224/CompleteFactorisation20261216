module

public import SmallFactorTreeGuarantee
public import Mathlib.Data.Nat.Size
public import MainInternalRecursiveEntry

@[expose] public section

/-! Astra 6.2. The rational-gate input to the actual main internal
search, instantiated by the bounded first-return genus-two dispatcher. -/
noncomputable section
namespace MainExecutedRationalGate
open Filter Finset Real SmallFactorDispatcher SmallFactorTreeGuarantee SmallFactorTreePrice
open GuardedCantorRecognition FifthPrintedGateWiring FifthWindowCase
open FifthIncoming FifthIncomingNormalization FifthOwnRationalPopulation MainInternalRational
open MainInternalRecursiveExecution
open scoped Classical BigOperators Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500

abbrev Tape (N y : ℕ) := Coins (N^3) y N.size (N^3)

def report (N y a : ℕ) (bits : Tape N y) : TreeResult a :=
  if h : 0<a ∧ a≤N^3 then
    ⟨some (SmallFactorDispatcher.run _ y N.size _ a h.1 h.2 bits),none⟩
  else ⟨none,none⟩

theorem reportCount (N y a : ℕ) (pos : 0<a) (bound : a≤N^3) :
    (incompleteTrees N y (report N y a)).card =
      count (fails (B:=N^3) (y:=y) (L:=N.size) (h:=N^3) pos bound) := by
  unfold count incompleteTrees
  congr 1
  ext bits
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,report,dif_pos (And.intro pos bound),
    TreeResult.report,globalFactor,Option.bind_none,Option.some.injEq,exists_eq_left',fails]

theorem fixedConfidence {N a : ℕ} (n : 0<N) (bound : a≤N^3) :
    16*(2*a.size)≤2^(128*N.size) := by
  have bits : a.size≤3*N.size := by
    apply Nat.size_le.mpr
    have upper := Nat.pow_lt_pow_left (Nat.lt_size_self N) (by decide : (3:ℕ)≠0)
    rw [←pow_mul,Nat.mul_comm N.size 3] at upper
    exact bound.trans_lt upper
  have np := Nat.size_pos.mpr n
  have exp : N.size+7≤128*N.size := by omega
  have linear := Nat.lt_two_pow_self (n := N.size)
  calc
    _ ≤ 128*N.size := by omega
    _ ≤ 128*(2^N.size) := Nat.mul_le_mul_left 128 linear.le
    _ = 2^(N.size+7) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exp

theorem allReports (rh : RiemannHypothesis) (lpp : PublishedFibres) :
    ∀ᶠ y : ℕ in atTop, ∀N a : ℕ,0<N → 0<a → a≤N^3 →
      16*(incompleteTrees N y (report N y a)).card ≤ Fintype.card (Tape N y) := by
  filter_upwards [allInputs rh lpp] with y good
  intro N a n pos bound
  rw [reportCount N y a pos bound]
  have tree := good (N^3) a N.size pos bound
  have cf := fixedConfidence n bound
  have chain := (Nat.mul_le_mul_right (count (fails (B:=N^3) (y:=y) (L:=N.size) (h:=N^3) pos bound)) cf).trans tree
  rw [show ∀x : ℕ,16*(2*a.size)*x=(2*a.size)*(16*x) from fun x => by ring] at chain
  exact Nat.le_of_mul_le_mul_left chain (Nat.mul_pos (by decide) (Nat.size_pos.mpr pos))

theorem cutoffTop : Tendsto FifthIncomingNormalization.y atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [mainRanges,timeTop.eventually_ge_atTop (log (k+1:ℝ)),
    timeTop.eventually_ge_atTop 1] with N ranges grows hp
  have q : log (k+1:ℝ)≤log (FifthIncomingNormalization.y N:ℝ) :=
    grows.trans ((by linarith : IntegerInputScales.H N≤1000*IntegerInputScales.H N).trans ranges.2.2.2.2.2.2.1)
  have x : (k+1:ℝ)≤FifthIncomingNormalization.y N := by
    apply (Real.log_le_log_iff (by positivity) (by dsimp [FifthIncomingNormalization.y,rationalCutoff]; positivity)).mp q
  exact_mod_cast (show (k:ℝ)≤FifthIncomingNormalization.y N by linarith)

theorem heightLe {N : ℕ} (hp : 0<N) : M N≤N := by
  have deg : 3≤mainDegree N := (ActualFieldDegree.rounding _).2.1
  have one : 1≤(mainDegree N:ℝ) := by exact_mod_cast (show 1≤mainDegree N by omega)
  have ep : 1/(mainDegree N:ℝ)≤1 := (div_le_iff₀ (by linarith : 0<(mainDegree N:ℝ))).mpr (by linarith)
  have n : (1:ℝ)≤N := by exact_mod_cast hp
  have ub := Real.rpow_le_rpow_of_exponent_le n ep
  rw [Real.rpow_one] at ub
  exact_mod_cast ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans ub)

theorem reached (rh : RiemannHypothesis) (lpp : PublishedFibres) :
    ∀ᶠ N : ℕ in atTop,∀Q r e : ℕ, r∈offsets (M N) →
    baseBits N≤e → e≤firstBits N → ∀k : Key N,∀v∈domain N Q r e k,
      16*(incompleteTrees N (FifthIncomingNormalization.y N)
        (report N (FifthIncomingNormalization.y N) (r*v.2-Q*v.1))).card ≤
        Fintype.card (Tape N (FifthIncomingNormalization.y N)) := by
  filter_upwards [cutoffTop.eventually (allReports rh lpp),FifthChildSchedule.liveRange,
    eventually_gt_atTop (0:ℕ)] with N price geometry n
  intro Q r e hr lo hi k v hv
  have rM : r≤M N := by have := (mem_Ioc.mp hr).2; omega
  have width := (widthRange lo hi).2
  have cm : childV N≤3*M N/4 := geometry.2.2.2.2
  have wm : internalWidth N e≤M N := by omega
  simp only [domain,FifthChildRationalPopulation.rawBox,mem_filter,mem_product] at hv
  with_reducible rcases hv with ⟨⟨_,bv⟩,lt,_,_,_,_⟩
  have vb : v.2≤M N := (mem_Ioc.mp bv).2.trans ((by omega : 3*internalWidth N e/4≤ internalWidth N e).trans wm)
  have mn := heightLe n
  have bd := Nat.mul_le_mul (rM.trans mn) (vb.trans mn)
  have third : N*N≤N^3 := by
    rw [pow_succ,pow_two]
    exact Nat.le_mul_of_pos_right _ n
  exact price N _ n (Nat.sub_pos_of_lt lt) ((Nat.sub_le _ _).trans (bd.trans third))

end MainExecutedRationalGate
#print axioms MainExecutedRationalGate.reached
