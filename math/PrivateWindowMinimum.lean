module

public import PrivateWindowPopulations
public import KalaiPhysicalFilter

@[expose] public section

/-! Astra 6.2. A finite field-independent lower bound for the actual
sampler mass of surviving balanced private norms. -/
noncomputable section
namespace PrivateWindowMinimum
open Filter Finset Real MainRoutedSchedule MainRoutedRational
open PrivateWindowPopulations KalaiClassLaw
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def admissible {N : ℕ} (h : Bin N → ℕ) : Prop :=
  ∀ j : Fin 5, (∑ i ∈ univ.filter (fun i : Bin N => i.1=j), h i)=MainRoutedSchedule.count N j ∧
    (∑ i ∈ univ.filter (fun i : Bin N => i.1=j), h i*expn i)=MainRoutedSchedule.count N j*centre N j
abbrev Profiles {N : ℕ} (b : Bin N → ℕ) :=
  {h : (i : Bin N) → Fin (b i + 1) // admissible (fun i => (h i).val)}
def choices {N : ℕ} (b : Bin N → ℕ) :=
  ∑ h : Profiles b, ∏ i : Bin N, (b i).choose (h.val i).val
def capacity {N : ℕ} (i : Bin N) : ℕ :=
  ⌊(lowEdge (expn i):ℝ)/(16*log (2*(lowEdge (expn i):ℝ)))⌋₊

theorem monotone {N : ℕ} {b c : Bin N → ℕ} (le : ∀ i,b i≤c i) :
    choices b ≤ choices c := by
  let lift (h : Profiles b) : Profiles c :=
    ⟨fun i => ⟨(h.val i).val,lt_of_lt_of_le (h.val i).isLt (Nat.succ_le_succ (le i))⟩,h.property⟩
  have inj : Function.Injective lift := by
    intro x y h
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrArg (fun z : Profiles c => (z.val i).val) h
  let f (h : Profiles c) := ∏ i : Bin N,(c i).choose (h.val i).val
  have term (h : Profiles b) : (∏ i : Bin N,(b i).choose (h.val i).val) ≤ f (lift h) :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => Nat.choose_le_choose _ (le i))
  have eq : (∑ h ∈ univ.image lift, f h) = ∑ h : Profiles b, f (lift h) :=
    sum_image (fun _ _ _ _ e => inj e)
  calc
    choices b ≤ ∑ h : Profiles b, f (lift h) := sum_le_sum (fun h _ => term h)
    _ = ∑ h ∈ univ.image lift, f h := eq.symm
    _ ≤ choices c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

def represented {N : ℕ} (mask : Mask N) := (univ : Finset (Reduced N)).filter
  (fun z => ∃ x : Draws mask, z.a=∏ p ∈ primes x,p)

theorem covered :
    ∀ᶠ N : ℕ in atTop, ∀ [IsDomain (Zsqrtd (disc N))] (mask : Mask N),
    (∀ i : Bin N,(lowEdge (expn i):ℝ)/(16*log (2*(lowEdge (expn i):ℝ)))≤(usable mask i).card) →
    choices (@capacity N) ≤ (represented mask).card := by
  filter_upwards [samplerClasses] with N classes
  intro dom mask bands
  have lower := monotone (c:=fun i => (usable mask i).card)
    (fun i => Nat.floor_le_of_le (bands i))
  obtain ⟨select,norm,inj⟩ := classes mask
  let f (x : Draws mask) : ↥(represented mask) :=
    ⟨select x,mem_filter.mpr ⟨mem_univ _,x,norm x⟩⟩
  have maps : Function.Injective f := by
    intro x y e
    have ep : select x=select y := congrArg Subtype.val e
    exact inj (congrArg KalaiAcceptedIdeal.Accepted.classOf ep)
  have count := Fintype.card_le_of_injective f maps
  rw [Fintype.card_coe,exactly] at count
  exact lower.trans count

theorem actualMass {N K : ℕ} (hN : 0 < N) (hK : cap N ≤ 2^K) (mask : Mask N) :
    HasSum (fun t : ℕ => ∑ x ∈ represented mask,
      (1-KalaiPhysicalFilter.physicalAcceptMass hK)^t*KalaiPhysicalFilter.physicalPairMass hK x)
      ((represented mask).card/(Fintype.card (Reduced N):ℝ)) := by
  have h := hasSum_sum (s:=represented mask)
    (fun z _ => KalaiPhysicalFilter.completed_physical_pair hN hK z)
  simpa only [sum_const,nsmul_eq_mul,mul_one_div] using h

end PrivateWindowMinimum
#print axioms PrivateWindowMinimum.covered
#print axioms PrivateWindowMinimum.actualMass
