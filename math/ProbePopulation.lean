module

public import ProbeDegreeOne
public import QuadraticProbeMass
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! Astra 6.2. Count the exact prime and root-index proposals, then turn
analytic log counts for actual inert probes into simultaneous usable probes. -/

noncomputable section
namespace ProbePopulation
open Finset Polynomial IsDedekindDomain SignedCertificates ProbeClassTest
open scoped NumberField Classical BigOperators

variable {f : ℤ[X]}

def trials (x d : ℕ) := (Ioc (x / 2) x) ×ˢ (univ : Finset (Fin d))

def proposal {d : ℕ} (roots : ℕ → List (Probe f)) (s : ℕ × Fin d) : Option (Probe f) :=
  if s.1.Prime then (roots s.1)[s.2.val]? else none

theorem trial_count (x d : ℕ) : (trials x d).card = (x - x / 2) * d := by
  simp [trials, card_product, Nat.card_Ioc]

theorem proposal_unique {d : ℕ} (roots : ℕ → List (Probe f))
    (unique : ∀ q, (roots q).Nodup) (primeLabel : ∀ q z, z ∈ roots q → z.p = q)
    {s t : ℕ × Fin d} {z : Probe f} (hs : proposal roots s = some z)
    (ht : proposal roots t = some z) : s = t := by
  obtain ⟨a,i⟩ := s
  obtain ⟨b,j⟩ := t
  have hi : (roots a)[i.val]? = some z := by
    by_cases ha : a.Prime
    · simpa [proposal, ha] using hs
    · simp [proposal, ha] at hs
  have hj : (roots b)[j.val]? = some z := by
    by_cases hb : b.Prime
    · simpa [proposal, hb] using ht
    · simp [proposal, hb] at ht
  have ab := (primeLabel a z (List.mem_of_getElem? hi)).symm.trans (primeLabel b z (List.mem_of_getElem? hj))
  subst b
  have ei : i.val = j.val := by
    obtain ⟨bi, eqi⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨bj, eqj⟩ := List.getElem?_eq_some_iff.mp hj
    exact (List.Nodup.getElem_inj_iff (unique a)).mp (eqi.trans eqj.symm)
  congr
  exact Fin.ext ei

theorem trial_of_probe {x d : ℕ} (roots : ℕ → List (Probe f))
    (bound : ∀ q, (roots q).length ≤ d) (z : Probe f)
    (inBand : z.p ∈ Ioc (x / 2) x) (mem : z ∈ roots z.p) :
    ∃ s ∈ trials x d, proposal roots s = some z := by
  obtain ⟨⟨i, hi⟩, eq⟩ := List.mem_iff_get.mp mem
  refine ⟨(z.p, ⟨i, hi.trans_le (bound _)⟩), mem_product.mpr ⟨inBand, mem_univ _⟩, ?_⟩
  simpa only [proposal, if_pos z.prime, List.getElem?_eq_getElem hi, Option.some.injEq, List.get_eq_getElem] using eq

/-- The numerator of the unconditioned mass of each actual eligible root is
one. Values of a rejected root index or a composite integer contribute none. -/
theorem eligible_mass {x d : ℕ} (roots : ℕ → List (Probe f))
    (bound : ∀ q, (roots q).length ≤ d) (unique : ∀ q, (roots q).Nodup)
    (primeLabel : ∀ q z, z ∈ roots q → z.p = q)
    (z : Probe f) (inBand : z.p ∈ Ioc (x / 2) x) (mem : z ∈ roots z.p) :
    ((trials x d).filter (fun s => proposal roots s = some z)).card = 1 := by
  obtain ⟨s, hs, eq⟩ := trial_of_probe roots bound z inBand mem
  apply card_eq_one.mpr
  refine ⟨s, ?_⟩
  ext t
  simp only [mem_filter, mem_singleton]
  exact ⟨fun h => proposal_unique roots unique primeLabel h.2 eq,
    fun ht => ht.symm ▸ ⟨hs, eq⟩⟩

theorem hit_density_of_log_mass {K : Type*} [Field K] [NumberField K]
    (b : 𝓞 K) (A : ℤ) (c : PublicFieldSquares.SquareClass K)
    (S I : Finset (Probe f)) (w : Probe f → ℝ) {l h M E : ℝ}
    (sub : I ⊆ S) (actualHit : ∀ q ∈ I, Hits b A q c)
    (lp : 0 < l) (weighted : ∀ q ∈ S, l ≤ w q ∧ w q ≤ h)
    (span : h ≤ 9*l/8) (small : E ≤ M/16)
    (upper : ∑ q ∈ S, w q ≤ M+E) (lower : M/2-E ≤ ∑ q ∈ I, w q) :
    3 * (S.filter (fun q => ¬ Hits b A q c)).card ≤ 2 * S.card := by
  have cnt := QuadraticProbeMass.hits S I w sub lp weighted span small upper lower
  have I_hits : I ⊆ S.filter (fun q => Hits b A q c) := fun q hq =>
    mem_filter.mpr ⟨sub hq, actualHit q hq⟩
  have enough := cnt.trans (Nat.mul_le_mul_left 3 (card_le_card I_hits))
  let yes := S.filter (fun q => Hits b A q c)
  let no := S.filter (fun q => ¬ Hits b A q c)
  have disjoint : Disjoint yes no := by
    apply disjoint_left.mpr
    intro q hy hn
    exact (mem_filter.mp hn).2 (mem_filter.mp hy).2
  have union : yes ∪ no = S := by
    ext q
    by_cases hq : Hits b A q c <;> simp [yes, no, hq]
  have partition : yes.card + no.card = S.card := by
    rw [← card_union_of_disjoint disjoint, union]
  change S.card ≤ 3 * yes.card at enough
  change 3 * no.card ≤ 2 * S.card
  omega

theorem simultaneous_from_log_mass {K : Type*} [Field K] [NumberField K]
    (b : 𝓞 K) (A : ℤ) (keep : ℕ → Prop) (S : Finset (Probe f))
    (H : Finset (PublicFieldSquares.SquareClass K)) (k : ℕ)
    (covered : ∀ c ∈ @selmerGroup (𝓞 K) _ _ K _ _ _
      (PublicIdealParity.badPlaces K (minpoly ℤ b) A keep) 2, c ≠ 1 → c ∈ H)
    (w : Probe f → ℝ) {l h M E : ℝ}
    (lp : 0 < l) (weighted : ∀ q ∈ S, l ≤ w q ∧ w q ≤ h)
    (span : h ≤ 9*l/8) (small : E ≤ M/16) (upper : ∑ q ∈ S, w q ≤ M+E)
    (inert : ∀ c ∈ H, ∃ I : Finset (Probe f), I ⊆ S ∧ (∀ q ∈ I, Hits b A q c) ∧
      M/2-E ≤ ∑ q ∈ I, w q) :
    3^k * ((ProbeTuples.tuples S k).filter (fun P => ¬ Usable b f A keep P)).card ≤
      H.card * 2^k * (ProbeTuples.tuples S k).card := by
  apply ProbeTuples.simultaneous b A keep S H k covered
  intro c hc
  obtain ⟨I, sub, hit, lower⟩ := inert c hc
  exact hit_density_of_log_mass b A c S I w sub hit lp weighted span small upper lower

end ProbePopulation

#print axioms ProbePopulation.eligible_mass
#print axioms ProbePopulation.simultaneous_from_log_mass
