module

public import MainFivePhysicalMass
public import Mathlib.Data.Nat.Size

@[expose] public section

noncomputable section
namespace MainPrivateScreenCharge
open Filter Finset Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation MainRoutedSchedule
open PrivateWindowPopulations PrivateWindowMinimum KalaiClassLaw
open scoped Classical BigOperators Topology
set_option maxHeartbeats 2200000
abbrev k := MainRoutedSchedule.count

theorem classUpper {N : ℕ} (pos : 0<N) : Fintype.card (Reduced N) ≤
    256*(normTargetBits N+6)^2*2^normTargetBits N := by
  let S:=normTargetBits N
  let K:=S+5
  have bits : N.size+2≤2*K := by dsimp only [S,K,normTargetBits]; omega
  have target : 4*N≤(2^K)^2 := by
    have u := Nat.pow_le_pow_right (by decide : 0<2) bits
    rw [pow_add,pow_two (2:ℕ),Nat.mul_comm 2 K,pow_mul] at u
    have d := Nat.lt_size_self N
    omega
  have small : cap N≤2^K := by
    by_contra! h
    have z:=Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)
    have sq:=Nat.sqrt_le (4*N)
    change cap N*cap N≤4*N at sq
    have capbound : (cap N)^2≤4*N := by simpa only [pow_two] using sq
    exact (not_lt_of_ge (capbound.trans target)) z
  have rate := (KalaiProposalNormalization.proposal_probability N K pos small).2
  rw [proposal_success small (KalaiRootBound.class_root_bound N)] at rate
  have den : 0<KalaiDyadicProposal.denominator K := mul_pos (Nat.cast_pos.mpr
    (card_pos.mpr (KalaiDyadicProposal.labels_nonempty K))) (by positivity)
  have base := (div_le_one (mul_pos (by norm_num) den)).mp rate
  have labels : (KalaiDyadicProposal.labels K).card≤(K+1)^2 := by
    unfold KalaiDyadicProposal.labels
    apply (card_filter_le _ _).trans
    rw [card_product,card_range,pow_two]
  have bb : Fintype.card (Reduced N) ≤ 4*((KalaiDyadicProposal.labels K).card*2^(K+1)) := by
    dsimp only [KalaiDyadicProposal.denominator] at base
    exact_mod_cast base
  have u:=bb.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ labels))
  calc
    _ ≤ _ := u
    _ = _ := by dsimp only [K,S]; rw [show normTargetBits N+5+1=normTargetBits N+6 by omega,pow_add]; ring

theorem target : ∀ᶠ N : ℕ in atTop, normTargetBits N ≤
    (∑ j : Fin 5,k N j*centre N j)+(∑ j : Fin 5,k N j) := by
  filter_upwards [PrivateWindowPopulations.ranges] with N range
  have kp (j : Fin 5) : 0<k N j := by
    by_contra! z
    have zero := Nat.eq_zero_of_le_zero z
    change MainRoutedSchedule.count N j=0 at zero
    have center : centre N j=0 := by simp only [centre,zero,Nat.cast_zero,div_zero,Nat.floor_zero]
    have b : 0∈Icc (centre N j-radius N j) (centre N j+radius N j) := by simp [center]
    exact (Nat.lt_irrefl 0) (range.1 ⟨j,0,b⟩)
  have each (j : Fin 5) : mass j*(normTargetBits N:ℝ)≤((k N j*centre N j+k N j:ℕ):ℝ) := by
    have up := Nat.lt_floor_add_one (mass j*(normTargetBits N:ℝ)/(k N j:ℝ))
    change mass j*(normTargetBits N:ℝ)/(k N j:ℝ)<(centre N j:ℝ)+1 at up
    have h := (div_lt_iff₀ (Nat.cast_pos.mpr (kp j))).mp up
    push_cast
    linarith only [h]
  have m : (∑ j : Fin 5,mass j)=1 := by norm_num [Fin.sum_univ_succ,mass]
  have t:=sum_le_sum (s:=univ) (fun j _ => each j)
  rw [←sum_mul,m,one_mul] at t
  rw [←sum_add_distrib]
  exact_mod_cast t

theorem widthCost :
    ∀ᶠ N : ℕ in atTop,∀ j : Fin 5,64*topBits N ≤ 8192*(N.size.size)^2*(2*radius N j+1) := by
  filter_upwards [MainRoutedSchedule.smallTime,(InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop 1]
    with N big size j
  have ss : 1≤N.size.size := size
  have npos : 0<N.size.size^2 := Nat.pow_pos (by omega : 0<N.size.size)
  have a := Nat.mod_lt (tagBits N j) npos
  have d := Nat.mod_add_div (tagBits N j) (N.size.size^2)
  change tagBits N j % N.size.size^2+N.size.size^2*radius N j=tagBits N j at d
  have top : topBits N ≤ 72*(tagBits N j) := by
    have x := mul_le_mul_of_nonneg_right (xfracRange j).1 (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
    have l : (100000000:ℝ)≤topBits N := by exact_mod_cast big.1
    exact_mod_cast (show (topBits N:ℝ)≤72*(tagBits N j:ℝ) by linarith only [l,x,(tagApprox (N:=N) j).1])
  nlinarith only [a,d,top,Nat.zero_le (N.size.size^2*radius N j)]

end MainPrivateScreenCharge
#print axioms MainPrivateScreenCharge.classUpper
#print axioms MainPrivateScreenCharge.target
#print axioms MainPrivateScreenCharge.widthCost
