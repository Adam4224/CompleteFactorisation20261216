module

public import TiltedSandwich
public import SmoothRatios

@[expose] public section

/-! Astra 6.2. Exact conversion between tilted atom masses and the
integer-floor smooth-number counts used by the physical sieve. -/
noncomputable section
namespace TiltedUnweight
open Finset Real TiltedEuler TiltedSandwich TiltedFourier SmoothRatios
open scoped Classical BigOperators

def cutoff (y : ℕ) (t : ℝ) : Finset (Smooth y) :=
  (Nat.smoothNumbersUpTo ⌊Real.exp t⌋₊ (y+1)).subtype (fun n => n∈Nat.smoothNumbers (y+1))
def block (y : ℕ) (l r : ℝ) := cutoff y r \ cutoff y l
def multiple (y : ℕ) (β t : ℝ) := partition y β*Real.exp (β*t)
def count (y : ℕ) (l r : ℝ) := Ψ y (Real.exp r)-Ψ y (Real.exp l)

theorem cutMem {y : ℕ} {m : Smooth y} {t : ℝ} : m∈cutoff y t ↔ Real.log m.val≤t := by
  have mp : 0<(m.val:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers m.property))
  rw [cutoff,mem_subtype,Nat.mem_smoothNumbersUpTo,and_iff_left m.property,Nat.le_floor_iff (Real.exp_pos _).le,
    ←Real.log_le_log_iff mp (Real.exp_pos t),Real.log_exp]

theorem cutCard (y : ℕ) (t : ℝ) : ((cutoff y t).card:ℝ)=Ψ y (Real.exp t) := by
  rw [cutoff,card_subtype,filter_true_of_mem (fun n hn => (Nat.mem_smoothNumbersUpTo.mp hn).2)]
  rfl

theorem blockMem {y : ℕ} {m : Smooth y} {l r : ℝ} :
    m∈block y l r ↔ Real.log m.val∈Set.Ioc l r := by
  rw [block,mem_sdiff,cutMem,cutMem,not_le];exact and_comm

theorem blockCard (y : ℕ) {l r : ℝ} (lr : l≤r) : ((block y l r).card:ℝ)=count y l r := by
  have sub : cutoff y l⊆cutoff y r := fun _ hm => cutMem.mpr ((cutMem.mp hm).trans lr)
  rw [block,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),cutCard,cutCard];rfl

theorem finiteMass (y : ℕ) (β l r : ℝ) :
    mass y β l r=∑m∈block y l r,prob y β m := by
  unfold mass
  rw [tsum_eq_sum (s:=block y l r) (fun m hm => by rw [hit,if_neg (fun h => hm (blockMem.mpr h)),mul_zero])]
  apply sum_congr rfl;intro m hm;rw [hit,if_pos (blockMem.mp hm),mul_one]

theorem cancel (y : ℕ) {β : ℝ} (bp : 0<β) (m : Smooth y) (t : ℝ) :
    multiple y β t*prob y β m=Real.exp (β*(t-Real.log m.val)) := by
  unfold multiple prob atom
  have n := partitionPos y bp
  rw [show β*(t-Real.log m.val)=β*t+ -β*Real.log m.val by ring,Real.exp_add]
  field_simp [n.ne'] <;> ring

theorem ones {α : Type*} (S : Finset α) : ((S.card:ℕ):ℝ)=∑_∈S,(1:ℝ) := by simp

theorem counts (y : ℕ) {β l r : ℝ} (bp : 0<β) (lr : l≤r) :
    multiple y β l*mass y β l r≤count y l r ∧ count y l r≤multiple y β r*mass y β l r := by
  rw [finiteMass,←blockCard y lr,mul_sum,mul_sum,ones]
  constructor
  · apply sum_le_sum;intro m hm;rw [cancel y bp]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos bp.le (sub_nonpos.mpr (blockMem.mp hm).1.le))
  · apply sum_le_sum;intro m hm;rw [cancel y bp]
    exact Real.one_le_exp (mul_nonneg bp.le (sub_nonneg.mpr (blockMem.mp hm).2))

theorem prefixUpper (y : ℕ) {β : ℝ} (bp : 0<β) (t : ℝ) :
    Ψ y (Real.exp t)≤multiple y β t := by
  have mp : 0≤multiple y β t := mul_nonneg (partitionPos y bp).le (Real.exp_pos _).le
  have probsum := (normalized y bp).tsum_eq
  have massBelow := (normalized y bp).summable.sum_le_tsum (cutoff y t) (fun m _ => nonnegative y bp m)
  rw [probsum] at massBelow
  have cap := mul_le_mul_of_nonneg_left massBelow mp
  rw [mul_sum,mul_one] at cap
  apply le_trans _ cap
  rw [←cutCard,ones]
  apply sum_le_sum;intro m hm;rw [cancel y bp]
  exact Real.one_le_exp (mul_nonneg bp.le (sub_nonneg.mpr (cutMem.mp hm)))

end TiltedUnweight
#print axioms TiltedUnweight.counts
#print axioms TiltedUnweight.prefixUpper
