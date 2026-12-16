module

public import PrivateWindowNorms
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. All balanced choices of prime subsets from the five actual
rounded windows give distinct canonical ideal classes. -/
noncomputable section
namespace PrivateWindowPopulations
open Filter Finset Real MainRoutedSchedule MainRoutedRational
open IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open KalaiClassLaw
open scoped Classical BigOperators Topology
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Bin (N : ℕ) := Σ j : Fin 5, ↥(Icc (centre N j - radius N j) (centre N j + radius N j))
abbrev expn {N : ℕ} (i : Bin N) : ℕ := i.2.val
abbrev Mask (N : ℕ) := Bin N → ℕ → Prop
def usable {N : ℕ} (bad : Mask N) (i : Bin N) :=
  UsableSplitSourceBand.usable (3*N) (lowEdge (expn i)) (bad i)

private theorem distinctFractions (i j : Fin 5) (hn : i ≠ j) :
    xfrac i+1/36 ≤ xfrac j ∨ xfrac j+1/36 ≤ xfrac i := by
  fin_cases i <;> fin_cases j <;> norm_num [xfrac] at *

theorem ranges : ∀ᶠ N : ℕ in atTop, (∀ i : Bin N, 0 < expn i) ∧
    Function.Injective (@expn N) := by
  filter_upwards [MainRoutedSchedule.windowBounds,MainRoutedSchedule.smallTime] with N h big
  have E : (0:ℝ) < topBits N := by exact_mod_cast (show 0 < topBits N by have := big.1; omega)
  have bounds (i : Bin N) := h i.1 (expn i) i.2.property
  constructor
  · intro i
    have low := mul_le_mul_of_nonneg_right (xfracRange i.1).1 E.le
    have a := (bounds i).1
    by_contra! z
    have zero : expn i = 0 := Nat.eq_zero_of_le_zero z
    rw [zero] at a
    norm_num at a
    linarith only [a,low,E]
  · intro i k same
    have eqj : i.1=k.1 := by
      by_contra n
      have aa := bounds i
      have bb := bounds k
      have ea : ((expn i-1:ℕ):ℝ)≤expn i := Nat.cast_le.mpr (Nat.sub_le _ _)
      have eb : ((expn k-1:ℕ):ℝ)≤expn k := Nat.cast_le.mpr (Nat.sub_le _ _)
      rcases distinctFractions _ _ n with diff|diff
      · have room := mul_le_mul_of_nonneg_right diff E.le
        rw [same] at aa ea
        nlinarith only [room,aa.2,bb.1,eb,E]
      · have room := mul_le_mul_of_nonneg_right diff E.le
        rw [same] at aa ea
        nlinarith only [room,bb.2,aa.1,ea,E]
    obtain ⟨j,s⟩ := i
    obtain ⟨k,t⟩ := k
    change j=k at eqj
    subst k
    exact congrArg (Sigma.mk j) (Subtype.ext same)

private theorem interval {N : ℕ} {mask : Mask N} {i : Bin N} {p : ℕ}
    (sp : 0 < expn i) (hp : p ∈ usable mask i) :
    2^(expn i-1)<p ∧ p≤2^expn i := by
  have h := (FifthIncoming.sourcePrimeData (mem_filter.mp hp).1).2
  change 2^(expn i-1)<p ∧ p≤2*2^(expn i-1) at h
  refine ⟨h.1,?_⟩
  have suc : expn i-1+1=expn i := by omega
  simpa only [←pow_succ',suc] using h.2

private theorem disjointBins {N : ℕ} (mask : Mask N)
    (pos : ∀ i : Bin N, 0 < expn i) (inj : Function.Injective (@expn N))
    (i j : Bin N) (different : i≠j) : Disjoint (usable mask i) (usable mask j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have pi := interval (pos i) hi
  have pj := interval (pos j) hj
  rcases lt_or_gt_of_ne (fun e => different (inj e)) with h|h
  · exact (not_lt_of_ge (pi.2.trans (Nat.pow_le_pow_right (by decide : 0<2)
      (show expn i≤expn j-1 by omega)))) pj.1
  · exact (not_lt_of_ge (pj.2.trans (Nat.pow_le_pow_right (by decide : 0<2)
      (show expn j≤expn i-1 by omega)))) pi.1

private theorem charge (N : ℕ) :
    (∑ j : Fin 5, MainRoutedSchedule.count N j * centre N j) ≤ normTargetBits N := by
  have term (j : Fin 5) :
      (MainRoutedSchedule.count N j:ℝ)*(centre N j:ℝ)≤mass j*normTargetBits N := by
    have z : 0≤mass j*(normTargetBits N:ℝ) := by unfold mass; positivity
    unfold centre
    by_cases h : MainRoutedSchedule.count N j=0
    · simp [h,z]
    · have k : (0:ℝ)<MainRoutedSchedule.count N j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      have a := Nat.floor_le (div_nonneg z k.le)
      linarith only [(le_div_iff₀ k).mp a]
  have m : (∑ j : Fin 5, mass j)=1 := by norm_num [Fin.sum_univ_succ,mass]
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => term j)
  rw [←Finset.sum_mul,m,one_mul] at b
  exact_mod_cast b

abbrev Profile {N : ℕ} (mask : Mask N) := (i : Bin N) → Fin ((usable mask i).card+1)
def Balanced {N : ℕ} {mask : Mask N} (h : Profile mask) : Prop :=
  ∀ j : Fin 5,
    (∑ i ∈ univ.filter (fun i : Bin N => i.1=j), (h i).val)=MainRoutedSchedule.count N j ∧
    (∑ i ∈ univ.filter (fun i : Bin N => i.1=j), (h i).val*expn i)=
      MainRoutedSchedule.count N j*centre N j

abbrev Choices {N : ℕ} {mask : Mask N} (h : Profile mask) :=
  (i : Bin N) → ↥((usable mask i).powersetCard (h i).val)
abbrev Draws {N : ℕ} (mask : Mask N) := Σ h : {h : Profile mask // Balanced h}, Choices h.val

def primes {N : ℕ} {mask : Mask N} (x : Draws mask) : Finset ℕ :=
  univ.biUnion (fun i => (x.2 i).val)

private theorem localData {N : ℕ} {mask : Mask N} (x : Draws mask) (i : Bin N) :
    (x.2 i).val ⊆ usable mask i ∧ (x.2 i).val.card=(x.1.val i).val :=
  mem_powersetCard.mp (x.2 i).property

theorem recover {N : ℕ} (mask : Mask N) (pos : ∀ i : Bin N, 0 < expn i)
    (inj : Function.Injective (@expn N)) (x : Draws mask) (i : Bin N) :
    (primes x) ∩ usable mask i = (x.2 i).val := by
  ext p
  constructor
  · intro hp
    obtain ⟨inSet,here⟩ := mem_inter.mp hp
    obtain ⟨z,_,atZ⟩ := mem_biUnion.mp inSet
    by_cases e : z=i
    · subst z; exact atZ
    · exact (Finset.disjoint_left.mp (disjointBins mask pos inj z i e)
        ((localData x z).1 atZ) here).elim
  · intro hp
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hp⟩,(localData x i).1 hp⟩

theorem primes_injective {N : ℕ} (mask : Mask N) (pos : ∀ i : Bin N, 0 < expn i)
    (inj : Function.Injective (@expn N)) : Function.Injective (@primes N mask) := by
  intro x y same
  have sameSet (i : Bin N) : (x.2 i).val=(y.2 i).val := by
    rw [←recover mask pos inj x,←recover mask pos inj y,same]
  have profile : x.1=y.1 := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact (localData x i).2.symm.trans ((congrArg Finset.card (sameSet i)).trans (localData y i).2)
  obtain ⟨h,x⟩ := x
  obtain ⟨k,y⟩ := y
  change h=k at profile
  subst k
  apply congrArg (Sigma.mk h)
  funext i
  exact Subtype.ext (sameSet i)

theorem productBound {N : ℕ} (mask : Mask N)
    (pos : ∀ i : Bin N, 0 < expn i) (inj : Function.Injective (@expn N))
    (x : Draws mask) : (∏ p ∈ primes x, p) ≤ 2^normTargetBits N := by
  have bins : ∀ i∈(univ : Finset (Bin N)), ∀ k∈(univ : Finset (Bin N)),
      i ≠ k → Disjoint (x.2 i).val (x.2 k).val := by
    intro i _ k _ ne
    exact (disjointBins mask pos inj i k ne).mono (localData x i).1 (localData x k).1
  have cap (i : Bin N) : (∏ p ∈ (x.2 i).val, p) ≤ 2^((x.1.val i).val*expn i) := by
    have pi := Finset.prod_le_prod (s:=(x.2 i).val)
      (fun p hp => (interval (pos i) ((localData x i).1 hp)).2)
    simpa only [prod_const,(localData x i).2,←pow_mul,Nat.mul_comm (expn i)] using pi
  have groups := Finset.sum_fiberwise (univ : Finset (Bin N)) Sigma.fst
    (fun i => (x.1.val i).val*expn i)
  have total : (∑ i : Bin N, (x.1.val i).val*expn i)≤normTargetBits N := by
    rw [←groups]
    exact (Finset.sum_congr rfl (fun j _ => (x.1.property j).2)).le.trans (charge N)
  have dis : Set.Pairwise ↑(univ : Finset (Bin N)) (Function.onFun Disjoint (fun i => (x.2 i).val)) :=
    fun i hi k hk ne => bins i hi k hk ne
  change (∏ p ∈ univ.biUnion (fun i => (x.2 i).val), p) ≤ _
  rw [Finset.prod_biUnion dis]
  have a := (Finset.prod_le_prod (s:=univ) (fun i _ => cap i))
  rw [Finset.prod_pow_eq_pow_sum] at a
  exact a.trans (Nat.pow_le_pow_right (by decide : 0<2) total)

theorem normSmall {N : ℕ} (npos : 0<N) {a : ℕ}
    (h : a ≤ 2^normTargetBits N) : a^2 < 3*N := by
  have bit : 2*normTargetBits N < N.size := by
    have z := Nat.size_pos.mpr npos
    unfold normTargetBits
    omega
  have powle := Nat.lt_size.mp bit
  have a2 := Nat.pow_le_pow_left h 2
  rw [←pow_mul,Nat.mul_comm (normTargetBits N) 2] at a2
  have z := a2.trans powle
  omega

theorem exactly (N : ℕ) (mask : Mask N) :
    Fintype.card (Draws mask) =
      ∑ h : {h : Profile mask // Balanced h}, ∏ i : Bin N, ((usable mask i).card).choose (h.val i).val := by
  change Fintype.card (Σ h : {h : Profile mask // Balanced h}, Choices h.val) = _
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro h _
  change Fintype.card ((i : Bin N) → ↥((usable mask i).powersetCard (h.val i).val)) = _
  simp only [Fintype.card_pi,Fintype.card_coe,card_powersetCard]

theorem samplerClasses :
    ∀ᶠ N : ℕ in atTop, ∀ [IsDomain (Zsqrtd (disc N))] (mask : Mask N),
      ∃ select : Draws mask → Reduced N,
        (∀ x, (select x).a = ∏ p ∈ primes x, p) ∧
        Function.Injective (fun x => (select x).classOf) := by
  filter_upwards [ranges,eventually_gt_atTop (0:ℕ)] with N range np
  intro inst mask
  let C := univ.image (@primes N mask)
  have small : ∀ S ∈ C,(∏ p ∈ S,p)^2<3*N := by
    intro S hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    exact normSmall np (productBound mask range.1 range.2 x)
  have hits : ∀ S ∈ C, ∀ p ∈ S, ∃ (P : ℕ) (bad : ℕ→Prop),
      p∈UsableSplitSourceBand.usable (3*N) P bad := by
    intro S hs p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact ⟨_,mask i,(localData x i).1 hi⟩
  obtain ⟨f,hf,hfi⟩ := PrivateWindowNorms.fromUsable C small hits
  let rep (x : Draws mask) : C := ⟨primes x,mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨fun x => f (rep x),fun x => hf _,?_⟩
  intro x y he
  exact primes_injective mask range.1 range.2 (congrArg Subtype.val (hfi he))

end PrivateWindowPopulations
#print axioms PrivateWindowPopulations.exactly
#print axioms PrivateWindowPopulations.samplerClasses
