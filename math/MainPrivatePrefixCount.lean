module

public import MainPrivateWeightedSubsets
public import MainPrivateCounterReserve

@[expose] public section

/-! Astra 6.2. Count the actual reduced norms satisfying all the
specified prime-window quotas, with the factorial in every window. -/
noncomputable section
namespace MainPrivatePrefixCount
open Finset Filter MainRoutedSchedule MainPrivateScreenReports MainPrivateScreenRepresented
open MainPrivatePrefixRoots MainPrivatePrefixEnvelope MainPrivateWindowReciprocal
open MainPrivateWeightedSubsets KalaiClassLaw
open scoped Classical BigOperators Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

abbrev Choice (J : Finset (Fin 5)) := J → Finset ℕ

def choices (N : ℕ) (J : Finset (Fin 5)) : Finset (Choice J) :=
  Fintype.piFinset (fun j : J => (tagPrimes N j.val).powersetCard (MainRoutedSchedule.count N j.val))

def choicePrimes {J : Finset (Fin 5)} (pick : Choice J) : Finset ℕ := univ.biUnion pick

def quotaForms (N : ℕ) (J : Finset (Fin 5)) : Finset (Reduced N) :=
  univ.filter (fun z => ∀ j∈J,truePass N z.a j)

def capCost (N : ℕ) : ℝ := 16*(cap N:ℝ)*((Nat.clog 2 (cap N):ℝ)+1)^2

def price (N : ℕ) (j : Fin 5) : ℝ :=
  288^MainRoutedSchedule.count N j/(MainRoutedSchedule.count N j).factorial

private theorem weighted_forms {N : ℕ} (S : Finset ℕ)
    (attrs : ∀p∈S,p.Prime ∧ p≠2 ∧ ¬(p:ℤ)∣disc N) :
    ((divisibleForms N (∏ p∈S,p)).card:ℝ) ≤ capCost N*(∏ p∈S,2/(p:ℝ)) := by
  let d := ∏ p∈S,p
  have dp : 0<d := prod_pos (fun p h => (attrs p h).1.pos)
  have fit := prefix_divisor_envelope S attrs
  change (divisibleForms N d).card*d≤_ at fit
  have e : (∏ p∈S,2/(p:ℝ))=(2:ℝ)^S.card/(d:ℝ) := by
    rw [prod_div_distrib,prod_const]
    simp only [d,Nat.cast_prod]
  change ((divisibleForms N d).card:ℝ) ≤ _
  rw [e,←mul_div_assoc]
  apply (le_div_iff₀ (Nat.cast_pos.mpr dp)).mpr
  have castFit : ((divisibleForms N d).card:ℝ)*(d:ℝ)≤
      16*(2:ℝ)^S.card*(cap N:ℝ)*((Nat.clog 2 (cap N):ℝ)+1)^2 := by exact_mod_cast fit
  exact castFit.trans_eq (by unfold capCost; ring)

private theorem window_weight_two {N : ℕ} {j : Fin 5}
    (small : (∑ p∈tagPrimes N j,1/(p:ℝ))≤144) :
    (∑ U∈(tagPrimes N j).powersetCard (MainRoutedSchedule.count N j),∏ p∈U,2/(p:ℝ))
      ≤ price N j := by
  let k := MainRoutedSchedule.count N j
  let v := (tagPrimes N j).powersetCard k
  have e : (∑ U∈v,∏ p∈U,2/(p:ℝ)) =
      (2:ℝ)^k*weightSum (tagPrimes N j) (fun p => 1/(p:ℝ)) k := by
    unfold weightSum
    rw [mul_sum]
    apply sum_congr rfl
    intro U h
    calc
      _ = ∏ p∈U,2*(1/(p:ℝ)) := by simp only [mul_one_div]
      _ = _ := by rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp h).2]
  rw [e]
  have h := mul_le_mul_of_nonneg_left (window_weight small) (by positivity : (0:ℝ)≤2^k)
  refine h.trans_eq ?_
  unfold price
  change 2^k * (144^k/(k.factorial:ℝ)) = _
  rw [←mul_div_assoc,←mul_pow]
  norm_num [k]

theorem quota_count {N : ℕ} (J : Finset (Fin 5))
    (small : ∀ j∈J,(∑ p∈tagPrimes N j,1/(p:ℝ))≤144)
    (disjoint : ∀ j∈J,∀k∈J,j≠k → Disjoint (tagPrimes N j) (tagPrimes N k))
    (attrs : ∀ j∈J,∀p∈tagPrimes N j,p≠2 ∧ ¬(p:ℤ)∣disc N) :
    ((quotaForms N J).card:ℝ)≤capCost N*(∏ j∈J,price N j) := by
  let C := choices N J
  let S := fun x : Choice J => choicePrimes x
  let dependent := fun x : Choice J => divisibleForms N (∏ p∈S x,p)
  have sub (x : Choice J) (hx : x∈C) (j : J) :
      x j ⊆ tagPrimes N j.val :=
    (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hx) j)).1
  have divide : quotaForms N J ⊆ C.biUnion dependent := by
    intro z hz
    have q := (mem_filter.mp hz).2
    have existsS (j : J) : ∃ U : Finset ℕ,U ⊆ trueWindowPrimes N z.a j.val ∧
        U.card=MainRoutedSchedule.count N j.val :=
      le_card_iff_exists_subset_card.mp (q j.val j.2)
    let x (j : J) := (existsS j).choose
    have isChoice : x∈C := by
      apply Fintype.mem_piFinset.mpr
      intro j
      have s := (existsS j).choose_spec
      refine mem_powersetCard.mpr ⟨fun p hp => ?_,s.2⟩
      have h := mem_filter.mp (s.1 hp)
      exact mem_filter.mpr ⟨h.1,h.2.1⟩
    have data (p : ℕ) (hp : p∈S x) : p.Prime ∧ p∣z.a := by
      obtain ⟨j,_,h⟩ := mem_biUnion.mp hp
      exact ⟨(mem_tagPrimes.mp (sub x isChoice j h)).2.1,
        (mem_filter.mp ((existsS j).choose_spec.1 h)).2.2⟩
    refine mem_biUnion.mpr ⟨x,isChoice,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact prime_prod_dvd (fun p hp => (data p hp).1) (fun p hp => (data p hp).2)
  have normed (x : Choice J) (hx : x∈C) :
      ((dependent x).card:ℝ) ≤ capCost N*(∏ j : J,∏ p∈x j,2/(p:ℝ)) := by
    have w := weighted_forms (S x) (fun p hp => by
      obtain ⟨j,_,h⟩ := mem_biUnion.mp hp
      have ptag := sub x hx j h
      exact ⟨(mem_tagPrimes.mp ptag).2.1,attrs j.val j.2 p ptag⟩)
    have sep : Set.PairwiseDisjoint (↑(univ : Finset J) : Set J) x := by
      intro j _ k _ ne
      exact (disjoint j.val j.2 k.val k.2 (fun e => ne (Subtype.ext e))).mono
        (sub x hx j) (sub x hx k)
    have split : (∏ p∈S x,2/(p:ℝ)) = (∏ j : J,∏ p∈x j,2/(p:ℝ)) :=
      prod_biUnion (s:=(univ : Finset J)) (t:=x) sep
    rw [split] at w
    exact w
  have fixCount : (quotaForms N J).card≤∑ x∈C,(dependent x).card :=
    (card_le_card divide).trans card_biUnion_le
  calc
    _ ≤ ∑ x∈C,((dependent x).card:ℝ) := by exact_mod_cast fixCount
    _ ≤ ∑ x∈C,capCost N*(∏ j : J,∏ p∈x j,2/(p:ℝ)) :=
      sum_le_sum normed
    _ = capCost N*(∏ j : J,∑ U∈(tagPrimes N j.val).powersetCard (MainRoutedSchedule.count N j.val),
        ∏ p∈U,2/(p:ℝ)) := by
      rw [←mul_sum]
      have reindex := Finset.prod_univ_sum
        (fun j : J => (tagPrimes N j.val).powersetCard (MainRoutedSchedule.count N j.val))
        (fun _ U => ∏ p∈U,2/(p:ℝ))
      exact congrArg (fun x : ℝ => capCost N*x) reindex.symm
    _ ≤ capCost N*(∏ j∈J,price N j) := by
      rw [←prod_attach J (price N)]
      apply mul_le_mul_of_nonneg_left _ (by unfold capCost; positivity)
      apply Finset.prod_le_prod₀
      · intro j _
        exact sum_nonneg (fun U _ => prod_nonneg (fun p _ => by positivity))
      · exact fun j _ => window_weight_two (small j.val j.2)

private theorem unramified {N p : ℕ} (prime : p.Prime) (p3 : 3<p) (rough : ¬p∣N) :
    ¬(p:ℤ)∣disc N := by
  intro h
  have neg : disc N = -((3:ℤ)*N) := by unfold disc; ring
  rw [neg,dvd_neg] at h
  have d : p∣3*N := by exact_mod_cast h
  exact (prime.dvd_mul.mp d).elim (fun e =>
    (not_le_of_gt p3) (Nat.le_of_dvd (by decide) e)) rough

theorem eventual_quota_count : ∀ᶠ N : ℕ in atTop,
    (∀ p : ℕ,p.Prime → p≤2^FifthWindowCase.topBits N → ¬p∣N) →
    ∀ J : Finset (Fin 5), ((quotaForms N J).card:ℝ)≤capCost N*(∏ j∈J,price N j) := by
  filter_upwards [eventual_windows] with N ⟨small,separate,bound⟩
  intro rough J
  exact quota_count J (fun j _ => small j) (fun j _ k _ => separate j k)
    (fun j _ p hp => by
      have e := bound j p hp
      have pP := (mem_tagPrimes.mp hp).2.1
      exact ⟨by omega,unramified pP e.1 (rough p pP e.2)⟩)

end MainPrivatePrefixCount
