module

public import FifthOwnRawSearch
public import PrivateVirtualUniform
public import BoundedGaussian

@[expose] public section

/-! Astra 6.2. The field denominator and offset really are uniform on
their original populations. Fresh binary rejection does not bias the
accepted denominator or offset, even if its proposal tape is capped. -/
noncomputable section
namespace OriginalRationalFieldDraw
open Finset Real FifthIncoming FifthOwnRationalPopulation
open FifthOwnRawSearch (rankSpace ranks rankHit rankHitCard)
open scoped Classical BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 4800000

def primeBand (M : ℕ) := Ioc (3*M/4) M
abbrev PrimeRank (M : ℕ) := Fin (rankSpace (primeBand M).card)
abbrev OffsetRank (M : ℕ) := Fin (rankSpace (offsets M).card)

def proposedPrime (M : ℕ) (k : PrimeRank M) : Option ℕ :=
  (ranks (primeBand M) k).filter (fun q=>decide q.Prime)

def proposedOffset (M : ℕ) (k : OffsetRank M) : Option ℕ :=
  ranks (offsets M) k

theorem primeSupport (M : ℕ) (k : PrimeRank M) (q : ℕ) :
    proposedPrime M k=some q ↔ q∈fieldPrimes M ∧ ranks (primeBand M) k=some q := by
  have member {p : ℕ} (h : ranks (primeBand M) k=some p) : p∈primeBand M := by
    unfold ranks at h
    split at h
    · obtain rfl := Option.some.inj h
      exact (Finset.equivFin (primeBand M)).symm ⟨k.val,by assumption⟩ |>.property
    · cases h
  cases h : ranks (primeBand M) k with
  | none => simp [proposedPrime,Option.filter,h]
  | some p =>
    by_cases prime : p.Prime
    · constructor
      · intro eq
        have same : p=q := by simpa [proposedPrime,Option.filter,h,prime] using eq
        subst q
        exact ⟨mem_filter.mpr ⟨member h,prime⟩,rfl⟩
      · rintro ⟨_,same⟩
        have eq := Option.some.inj same
        subst q
        simp [proposedPrime,Option.filter,h,prime]
    · constructor
      · simp [proposedPrime,Option.filter,h,prime]
      · rintro ⟨hq,eq⟩
        have e := Option.some.inj eq
        subst q
        exact (prime (mem_filter.mp hq).2).elim

theorem onePrimeRank (M : ℕ) {q : ℕ} (hq : q∈fieldPrimes M) :
    ((univ : Finset (PrimeRank M)).filter (fun k=>proposedPrime M k=some q)).card=1 := by
  have sub : ({q} : Finset ℕ)⊆primeBand M := by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    exact (mem_filter.mp hq).1
  have same : ((univ : Finset (PrimeRank M)).filter (fun k=>proposedPrime M k=some q))=
      rankHit (primeBand M) {q} := by
    ext k
    simp only [mem_filter,mem_univ,true_and,rankHit,mem_singleton,exists_eq_left,
      primeSupport,hq,true_and]
  rw [same,rankHitCard sub,card_singleton]

theorem oneOffsetRank (M : ℕ) {r : ℕ} (hr : r∈offsets M) :
    ((univ : Finset (OffsetRank M)).filter (fun k=>proposedOffset M k=some r)).card=1 := by
  have sub : ({r} : Finset ℕ)⊆offsets M := by simpa
  have same : ((univ : Finset (OffsetRank M)).filter (fun k=>proposedOffset M k=some r))=
      rankHit (offsets M) {r} := by
    ext k
    simp only [rankHit,mem_filter,mem_univ,true_and,mem_singleton,exists_eq_left] <;> rfl
  rw [same,rankHitCard sub,card_singleton]

def primeRate (M : ℕ) : ℝ := (fieldPrimes M).card/(rankSpace (primeBand M).card:ℝ)
def offsetRate (M : ℕ) : ℝ := (offsets M).card/(rankSpace (offsets M).card:ℝ)

private theorem exactProbability {α : Type*} [Fintype α] (p : α→Prop) (A : Finset α)
    (h : ∀x,x∈A↔p x) : PrivateVirtualUniform.prob p=(A.card:ℝ)/Fintype.card α := by
  rw [PrivateVirtualUniform.prob_card]
  have e : ((univ : Finset α).filter p)=A := by
    ext a
    simp only [mem_filter,mem_univ,true_and,h]
  rw [e]

theorem primeRateActual (M : ℕ) :
    PrivateVirtualUniform.prob (fun k : PrimeRank M=>proposedPrime M k≠none)=primeRate M := by
  have same : ((univ : Finset (PrimeRank M)).filter (fun k=>proposedPrime M k≠none))=
      rankHit (primeBand M) (fieldPrimes M) := by
    ext k
    simp only [mem_filter,mem_univ,true_and,rankHit]
    constructor
    · intro h
      cases e : proposedPrime M k with
      | none => exact (h e).elim
      | some q =>
        have d := (primeSupport M k q).mp e
        exact ⟨q,d.1,d.2⟩
    · rintro ⟨q,qm,d⟩
      rw [(primeSupport M k q).mpr ⟨qm,d⟩]
      exact Option.some_ne_none _
  rw [exactProbability _ (rankHit (primeBand M) (fieldPrimes M)) (fun k=>by rw [←same]; simp)]
  rw [rankHitCard (show fieldPrimes M⊆primeBand M from filter_subset _ _)]
  simp only [primeRate,PrimeRank,Fintype.card_fin]

theorem offsetRateActual (M : ℕ) :
    PrivateVirtualUniform.prob (fun k : OffsetRank M=>proposedOffset M k≠none)=offsetRate M := by
  have same : ((univ : Finset (OffsetRank M)).filter (fun k=>proposedOffset M k≠none))=
      rankHit (offsets M) (offsets M) := by
    ext k
    simp only [rankHit,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      change ranks (offsets M) k ≠ none at h
      cases r : ranks (offsets M) k with
      | none => exact (h r).elim
      | some x =>
        refine ⟨x,?_,rfl⟩
        unfold ranks at r
        split at r
        · obtain rfl := Option.some.inj r
          exact (Finset.equivFin (offsets M)).symm ⟨k.val,by assumption⟩ |>.property
        · cases r
    · rintro ⟨x,_,h⟩
      change ranks (offsets M) k ≠ none
      rw [h]
      exact Option.some_ne_none _
  rw [exactProbability _ (rankHit (offsets M) (offsets M)) (fun k=>by rw [←same]; simp)]
  rw [rankHitCard (subset_refl _)]
  simp only [offsetRate,OffsetRank,Fintype.card_fin]

def finiteMean (M tQ tr : ℕ) (f : Option (ℕ×ℕ)→ℝ) : ℝ :=
  BoundedGaussian.trial (primeRate M)
    ((∑Q∈fieldPrimes M,BoundedGaussian.trial (offsetRate M)
      ((∑r∈offsets M,f (some (Q,r)))/(rankSpace (offsets M).card:ℝ)) (f none) tr)
      /(rankSpace (primeBand M).card:ℝ)) (f none) tQ

theorem finiteLaw {M : ℕ} (env : 0<envSize M) (tQ tr : ℕ) (f : Option (ℕ×ℕ)→ℝ) :
    finiteMean M tQ tr f=
      (1-(1-primeRate M)^tQ)*(1-(1-offsetRate M)^tr)*originalMean M (fun Q r=>f (some (Q,r)))+
      (1-(1-(1-primeRate M)^tQ)*(1-(1-offsetRate M)^tr))*f none := by
  have q0 : 0<((fieldPrimes M).card:ℝ) := by
    by_contra! qz
    have zero := le_antisymm qz (Nat.cast_nonneg (fieldPrimes M).card)
    rw [envSize,zero,zero_mul] at env
    exact (lt_irrefl _ env)
  have r0 : 0<((offsets M).card:ℝ) := by
    by_contra! rz
    have zero := le_antisymm rz (Nat.cast_nonneg (offsets M).card)
    rw [envSize,zero,mul_zero] at env
    exact (lt_irrefl _ env)
  have qd : 0<(rankSpace (primeBand M).card:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rd : 0<(rankSpace (offsets M).card:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have p0 : 0<primeRate M := div_pos q0 qd
  have s0 : 0<offsetRate M := div_pos r0 rd
  unfold finiteMean
  rw [BoundedGaussian.trialLaw _ _ _ p0]
  simp_rw [BoundedGaussian.trialLaw _ _ _ s0]
  unfold originalMean envSize primeRate offsetRate
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_div]
  field_simp [q0.ne',r0.ne',qd.ne',rd.ne']
  ring

theorem primeRateLower (rh : RiemannHypothesis) {M : ℕ} (big : 32≤M)
    (primeError : primePrice M≤(M:ℝ)/32) : 1/(16*log (M:ℝ))≤primeRate M := by
  have cp : 0<(primeBand M).card := by rw [primeBand,Nat.card_Ioc]; omega
  have rooms : (primeBand M).card≤M := by rw [primeBand,Nat.card_Ioc]; omega
  have lim := (FifthChildRationalPopulation.rankSpaceBounds cp).2.trans (Nat.mul_le_mul_left 2 rooms)
  have rc : (rankSpace (primeBand M).card:ℝ)≤2*M := by exact_mod_cast lim
  have lp := log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le big))
  have hp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le big)
  have rp : 0<(rankSpace (primeBand M).card:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have s := fieldCount rh big primeError
  have cmp : (M:ℝ)/(8*log (M:ℝ))/(2*M)=1/(16*log (M:ℝ)) := by field_simp [hp.ne',lp.ne'] <;> ring
  rw [←cmp]
  exact (div_le_div_of_nonneg_left (div_nonneg hp.le (by positivity)) rp rc).trans
    (div_le_div_of_nonneg_right s rp.le)

theorem offsetRateLower {M : ℕ} (big : 32≤M) : 1/2≤offsetRate M := by
  have cp : 0<(offsets M).card := by rw [offsets,Nat.card_Ioc]; omega
  have rp : 0<(rankSpace (offsets M).card:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have both : (rankSpace (offsets M).card:ℝ)≤2*(offsets M).card := by
    exact_mod_cast (FifthChildRationalPopulation.rankSpaceBounds cp).2
  apply (le_div_iff₀ rp).mpr
  linarith only [both]

end OriginalRationalFieldDraw
#print axioms OriginalRationalFieldDraw.onePrimeRank
#print axioms OriginalRationalFieldDraw.oneOffsetRank
#print axioms OriginalRationalFieldDraw.finiteLaw
#print axioms OriginalRationalFieldDraw.primeRateLower
