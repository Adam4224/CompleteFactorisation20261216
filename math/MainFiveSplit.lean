module

public import MainTopUsableSplit

@[expose] public section

/-! Astra 6.2. A common-field union bound for the five dyadic source
windows using the private split character and both numerical deletions. -/
noncomputable section
namespace MainFiveSplit
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization MainRoutedSchedule FifthIncomingAllPrimes FifthOwnRationalPopulation
open MainRoutedRational (lowEdge)
open MainActualRecursiveMass MainActualRecursiveTree MainTopRecursiveInterface
open FifthCleanOctaves (onField fieldMono)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

abbrev Early := Fin 5→ℕ→ℕ→List (Option ℤ)→ℕ→Prop

def short {n : ℕ} (N : ℕ) (early : Early) (bad : Mask) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (xs : List (Option ℤ)) : Prop :=
  ∃(j : Fin 5) (s : ℕ),Bands N j s ∧
    ((UsableSplitSourceBand.usable (3*N) (lowEdge s)
     (if j.val<3 then early j Q r xs else fun p=>MainTopRecursiveClean.fails bad N n p Q r f xs)).card:ℝ)<
       (lowEdge s:ℝ)/(16*log (2*(lowEdge s:ℝ)))

private theorem addField (u : Sampler) (N n : ℕ) (f g : ℕ→ℕ→List (Option ℤ)→ℝ) :
    onField u N n (fun Q r xs => f Q r xs+g Q r xs)=onField u N n f+onField u N n g := by
  have add (k : ℕ) (a b : List (Option ℤ)→ℝ) :
      SamplerTransfer.vector u.mean k (fun xs => a xs+b xs)=
        SamplerTransfer.vector u.mean k a+SamplerTransfer.vector u.mean k b := by
    induction k generalizing a b with
    | zero => rfl
    | succ k ih =>
      change u.mean (fun z => SamplerTransfer.vector u.mean k (fun xs => a (z::xs)+b (z::xs)))=_
      simp_rw [ih]
      exact drawAdd _ _ _ _ _ _
  unfold onField
  simp_rw [add]
  simp only [originalMean,sum_add_distrib,add_div]

theorem combined (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,(deg : n+2=mainDegree N) → Odd N →
      (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (mo : F.Monic) (ir : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A:=asInternal deg mo ir fd base
      let bad:=failedTree A N.size.size (firstBits N)
      let u:=originalSampler N large sp
      ∀(early : Early) (scarce : ℕ→ℕ→List (Option ℤ)→Prop) (b : ℝ),
      (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs,¬scarce Q r xs → ∀(j : Fin 5) (s : ℕ),
        j.val<3 → Bands N j s →
        (((sourcePrimes (lowEdge s)).filter (early j Q r xs)).card:ℝ)≤((sourcePrimes (lowEdge s)).card:ℝ)/4) →
      onField u N n (fun Q r xs=>if scarce Q r xs then 1 else 0)≤b →
      onField u N n (fun Q r xs=>if short N early bad base.form Q r xs then 1 else 0)≤b+1/16 := by
  filter_upwards [MainTopUsableSplit.simultaneous rh grh,MainTopUsableSplit.allBands rh grh] with N top bands
  intro n deg odd rough F mo ir fd base large sp A bad u early scarce b cap budget
  have tb:=top n deg odd rough F mo ir fd base large sp
  let f:=fun Q r xs=>if scarce Q r xs then (1:ℝ) else 0
  let g:=fun Q r xs=>if MainTopUsableSplit.shortfall bad N n Q r base.form xs then (1:ℝ) else 0
  have cost : onField u N n (fun Q r xs=>if short N early bad base.form Q r xs then 1 else 0)≤
      onField u N n (fun Q r xs=>f Q r xs+g Q r xs) := by
    apply fieldMono
    intro Q hQ r hr xs
    by_cases sh : short N early bad base.form Q r xs
    · obtain ⟨j,s,band,fail⟩:=sh
      have sh' : short N early bad base.form Q r xs:=⟨j,s,band,fail⟩
      rw [if_pos sh']
      by_cases sc : scarce Q r xs
      · simp only [f,g,if_pos sc];split <;> norm_num
      by_cases first : j.val<3
      · rw [if_pos first] at fail
        exact ((not_lt_of_ge (bands j s band odd _ (cap Q hQ r hr xs sc j s first band))) fail).elim
      · have rt : route j=0 := (show ∀i : Fin 5,¬i.val<3 → route i=0 by decide) j first
        rw [if_neg first] at fail
        have stop : MainTopUsableSplit.shortfall bad N n Q r base.form xs:=⟨j,s,rt,band,fail⟩
        simp only [f,g,if_neg sc,if_pos stop,zero_add,le_refl]
    · rw [if_neg sh]
      dsimp only [f,g]
      split <;> split <;> norm_num
  rw [addField] at cost
  exact cost.trans (add_le_add budget tb)
end MainFiveSplit
#print axioms MainFiveSplit.combined
