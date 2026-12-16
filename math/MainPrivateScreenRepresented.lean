module

public import MainPrivateScreenReports
public import PrivateWindowMinimum

@[expose] public section

/-! Astra 6.2. The balanced norms counted by the actual five-window
field mask pass the numerical screens on complete reports. -/
noncomputable section
namespace MainPrivateScreenRepresented
open Finset Filter Real
open PrivateWindowPopulations PrivateWindowMinimum MainPrivateScreenReports
open MainRoutedSchedule KalaiClassLaw
open scoped Classical BigOperators Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

def trueWindowPrimes (N a : ℕ) (j : Fin 5) : Finset ℕ :=
  (range (cutoff N j+1)).filter (fun p => Tagged N j p ∧ p∣a)

def truePass (N a : ℕ) (j : Fin 5) : Prop :=
  MainRoutedSchedule.count N j ≤ (trueWindowPrimes N a j).card

theorem bound_cutoff {N : ℕ} (rangeBound : ∀ (j : Fin 5) (s : ℕ),Bands N j s →
      (s:ℝ)≤xfrac j*(FifthWindowCase.topBits N:ℝ))
    {j : Fin 5} {p : ℕ} (hp : Tagged N j p) : p≤cutoff N j := by
  obtain ⟨_,s,bs,ps⟩ := hp
  have rb := rangeBound j s bs
  have idx : s≤tagBits N j := by
    unfold tagBits
    apply (Nat.le_div_iff_mul_le (by decide : 0<36)).mpr
    have e : (s:ℝ)*36≤((j.val+1:ℕ):ℝ)^2*(FifthWindowCase.topBits N:ℝ) := by
      unfold xfrac at rb
      linarith only [rb]
    exact_mod_cast e
  exact (mem_Ioc.mp ps).2.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) idx)

theorem cutoff_mono (N : ℕ) {j k : Fin 5} (h : j≤k) : cutoff N j≤cutoff N k := by
  unfold cutoff
  apply Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
  unfold tagBits
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_left (Nat.succ_le_succ h) _

theorem passes_sound {N a : ℕ} {j : Fin 5} (s : State a)
    (bounds : ∀ p,Tagged N j p → p≤cutoff N j) (h : passes N j s) :
    truePass N a j := by
  apply h.trans (card_le_card _)
  intro p hp
  obtain ⟨found,tag⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bounds p tag)),tag,(s.prime_dvd found).2⟩

private theorem in_usable {N : ℕ} {a : Mask N} (positive : ∀ i : Bin N,0<expn i)
    {i : Bin N} {p : ℕ} (hp : p∈usable a i) :
    Tagged N i.1 p := by
  have src := FifthIncoming.sourcePrimeData (mem_filter.mp hp).1
  change p.Prime ∧ 2^(expn i-1)<p ∧ p≤2*2^(expn i-1) at src
  have eq : expn i-1+1=expn i := by have h:=positive i; omega
  refine ⟨src.1,expn i,i.2.property,mem_Ioc.mpr ⟨src.2.1,?_⟩⟩
  simpa only [←pow_succ',eq] using src.2.2

private theorem chosen {N : ℕ} {mask : Mask N} (x : Draws mask) (i : Bin N) :
    (x.2 i).val ⊆ usable mask i ∧ (x.2 i).val.card=(x.1.val i).val :=
  mem_powersetCard.mp (x.2 i).property

private theorem chosen_disjoint {N : ℕ} {mask : Mask N}
    (positive : ∀ i : Bin N,0<expn i) (indices : Function.Injective (@expn N))
    (x : Draws mask) {i k : Bin N} (ne : i≠k) :
    Disjoint (x.2 i).val (x.2 k).val := by
  apply Finset.disjoint_left.mpr
  intro p hi hk
  have ti := FifthIncoming.sourcePrimeData (mem_filter.mp ((chosen x i).1 hi)).1
  have tk := FifthIncoming.sourcePrimeData (mem_filter.mp ((chosen x k).1 hk)).1
  change p.Prime ∧ 2^(expn i-1)<p ∧ p≤2*2^(expn i-1) at ti
  change p.Prime ∧ 2^(expn k-1)<p ∧ p≤2*2^(expn k-1) at tk
  have ei : expn i-1+1=expn i := by have h:=positive i; omega
  have ek : expn k-1+1=expn k := by have h:=positive k; omega
  have pi : p≤2^expn i := by simpa only [←pow_succ',ei] using ti.2.2
  have pk : p≤2^expn k := by simpa only [←pow_succ',ek] using tk.2.2
  rcases lt_or_gt_of_ne (fun e => ne (indices e)) with h|h
  · exact (not_lt_of_ge (pi.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show expn i≤expn k-1 by omega)))) tk.2.1
  · exact (not_lt_of_ge (pk.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show expn k≤expn i-1 by omega)))) ti.2.1

private theorem represented_divisor {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (h : p∣∏ q ∈ s,q) (pr : ∀q∈s,q.Prime) : p∈s := by
  induction s using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using h)).elim
  | @insert q s no ih =>
    rw [Finset.prod_insert no] at h
    rcases hp.dvd_mul.mp h with e|e
    · rw [(Nat.prime_dvd_prime_iff_eq hp (pr q (mem_insert_self _ _))).mp e]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (ih e (fun r hr => pr r (mem_insert_of_mem hr)))

/-- The actual arithmetic source predicate for the five numerical
screens and the completion check, at the endpoint's canonical norm. -/
structure CleanNorm (N a : ℕ) : Prop where
  quota : ∀ j : Fin 5,truePass N a j
  support : ∀ p : ℕ,p.Prime → p∣a → p≤cutoff N 4 ∧ ∃ j : Fin 5,Tagged N j p

theorem covered_norm {N : ℕ} {mask : Mask N}
    (positive : ∀ i : Bin N,0<expn i) (indices : Function.Injective (@expn N))
    (rangeBound : ∀ (j : Fin 5) (s : ℕ),Bands N j s →
      (s:ℝ)≤xfrac j*(FifthWindowCase.topBits N:ℝ))
    {z : Reduced N} (hz : z∈represented mask) :
    CleanNorm N z.a := by
  obtain ⟨_,x,e⟩ := mem_filter.mp hz
  have tag (p : ℕ) (hp : p∈primes x) : ∃ j : Fin 5,Tagged N j p := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    exact ⟨i.1,in_usable positive ((chosen x i).1 h)⟩
  have prime (p : ℕ) (hp : p∈primes x) : p.Prime :=
    (tag p hp).choose_spec.1
  constructor
  · intro j
    let pieces := (univ : Finset (Bin N)).filter (fun i => i.1=j)
    let P := pieces.biUnion (fun i => (x.2 i).val)
    have c : P.card = count N j := by
      rw [card_biUnion (fun i _ k _ ne => chosen_disjoint positive indices x ne)]
      simp_rw [(chosen x _).2]
      exact (x.1.property j).1
    apply c.ge.trans (card_le_card _)
    intro p hp
    obtain ⟨i,hi,inP⟩ := mem_biUnion.mp hp
    have ij : i.1=j := (mem_filter.mp hi).2
    have tg : Tagged N j p := ij ▸ in_usable positive ((chosen x i).1 inP)
    have div : p∣z.a := by
      rw [e]
      exact dvd_prod_of_mem (fun n => n) (mem_biUnion.mpr ⟨i,mem_univ _,inP⟩)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound_cutoff rangeBound tg)),tg,div⟩
  · intro p pp pd
    have inP := represented_divisor pp (e ▸ pd) prime
    obtain ⟨j,hj⟩ := tag p inP
    refine ⟨(bound_cutoff rangeBound hj).trans (cutoff_mono N ?_),j,hj⟩
    exact Fin.le_last j

theorem eventually_covered_norm :
    ∀ᶠ N : ℕ in atTop,∀ mask : Mask N,∀ z∈represented mask,CleanNorm N z.a := by
  filter_upwards [PrivateWindowPopulations.ranges,windowBounds] with N ranges widths
  exact fun _ _ h => covered_norm ranges.1 ranges.2 (fun j n k => (widths j n k).2) h

theorem covered_passes {N a : ℕ} (c : CleanNorm N a) (j : Fin 5)
    (s : State a) (R : Report N j s.remaining) (h : Safe R) :
    passes N j (advance s R) :=
  passes_from_primes s R h (trueWindowPrimes N a j) (c.quota j)
    (fun _ hp => ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2,
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩)

theorem covered_launches {N a : ℕ} (c : CleanNorm N a)
    (s : State a) (R : Report N 4 s.remaining) (h : Safe R) :
    launchable N (advance s R) := launch_from_primes s R h c.support

end MainPrivateScreenRepresented
