module

public import LateMainSourceIncidenceSite

@[expose] public section

/-! Astra 6.2. Charge each lost actual late main source point at its
admissible marked child and unique rational prime on the same finite tape. -/
noncomputable section
namespace LateMainSourceIncidence

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open MainRoutedRational FifthOwnRationalPopulation
open NativeLateMainFixedCount (centre)
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth childCeiling)
open FifthSourceIncidence (pointSlope)
open scoped Classical Topology BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

def lostPoints {ι : Type*} (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (k N n : ℕ) (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  (NativeLateMainFixedCount.ordinary k N j p Q r f xs).filter (fun v =>
    ∃i, q i∣FieldIncidences.norm (sampledForm Q r f xs) v ∧ bad i Q r (pointSlope (q i) v) xs)

def rawLoss {ι : Type*} (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (k N n : ℕ) (j : Fin 5) (P Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ :=
  if IsUnit (Q:ZMod N) then
    ∑p∈sourcePrimes P, (lostPoints q bad k N n j p Q r f xs).card/((sourcePrimes P).card*centre k N j p)
  else 0

def load {k N n q : ℕ} [NeZero q] (j : Fin 5) (P : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :
    ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ :=
  fun Q r t xs=>if IsUnit (Q:ZMod N) then
    sourceLoad (y N) (childCeiling k N j) (M N) (sourceWidth k N j) P f
    (fun Q r _ => sourceWeight q (y N) (M N) (sourceWidth k N j) P Q r
      (centre k N j) (fun _ _ _ => True)) Q r t xs else 0

def originalLoss {ι : Type*} (u : Sampler) (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (k N n : ℕ) (j : Fin 5) (P : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) : ℝ :=
  originalMean (M N) (fun Q r => SamplerTransfer.vector u.mean (n+2)
    (rawLoss q bad k N n j P Q r (f Q r)))

def incomingDebit {k N n q : ℕ} [NeZero q] (u : Sampler) (j : Fin 5) (P : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) : ℝ :=
  markedMean u (M N) f (fun Q r t xs => if bad Q r t xs then load (k:=k) (N:=N) j P f Q r t xs else 0)

theorem pointwise {ι : Type*} [Fintype ι] (q : ι→ℕ) [∀i,Fact (q i).Prime]
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    {k N n P Q r : ℕ} (j : Fin 5) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (yp : y N≤P) (qQ : ∀i,q i<Q) (qV : ∀i,q i≤sourceWidth k N j/2) (qN : ∀i,¬q i∣N)
    (τ0 : ∀p∈sourcePrimes P,0≤centre k N j p)
    (f : FieldIncidences.Form (n+2)) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (xs : List (Option ℤ)) (len : xs.length=n+2) :
    rawLoss q bad k N n j P Q r f xs≤∑i,∑t : ZMod (q i),
      if marked Q r f t xs then
        if bad i Q r t xs then load (k:=k) (N:=N) j P (fun _ _ => f) Q r t xs else 0
      else 0 := by
  by_cases unit : IsUnit (Q:ZMod N)
  · rw [rawLoss,if_pos unit]
    let V := sourceWidth k N j
    let B := sourcePrimes P
    let S := fun p => lostPoints q bad k N n j p Q r f xs
    let weight (p : ℕ) := (1:ℝ)/(B.card*centre k N j p)
    let T := fun i (t : ZMod (q i)) => sourcePoints (q i) (y N) (M N) V P Q r t
    let g := fun i (t : ZMod (q i)) p v =>
      if v∈T i t ∧ FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators (q i) (y N) (M N) V p ∧
        marked Q r f t xs ∧ bad i Q r t xs then
        weight p*sourcePointTest (q i) (childCeiling k N j) Q r f t v xs
      else 0
    have nonneg (i : ι) (t : ZMod (q i)) (p : ℕ) (hp : p∈B) (v : ℕ×ℕ) : 0≤g i t p v := by
      dsimp only [g]
      split
      · exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (τ0 p hp)))
          (sourcePointUnit f t v xs).1
      · exact le_rfl
    have witness (p : ℕ) (hp : p∈B) (v : ℕ×ℕ) (hv : v∈S p) :
        weight p≤∑i,∑t,g i t p v := by
      simp only [S,lostPoints,mem_filter] at hv
      obtain ⟨point,i,dv,fail⟩ := hv
      let t := pointSlope (q i) v
      have ch := by
        with_reducible
          exact @LateMainSourceIncidenceSite.chargedPoint k N n p (q i) P Q r (inferInstance) j hp hQ hr
            (qQ i) (qV i) (qN i) f anchor xs len v point dv
      obtain ⟨hit,pooled,tag,test⟩ := ch
      have yes : v∈T i t ∧
          FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators (q i) (y N) (M N) V p ∧
          marked Q r f t xs ∧ bad i Q r t xs := ⟨pooled,tag,hit,fail⟩
      have eq : g i t p v=weight p := by
        dsimp only [g]
        rw [if_pos yes,test,mul_one]
      rw [←eq]
      have first : g i t p v≤∑s : ZMod (q i),g i s p v :=
        single_le_sum (fun s _ => nonneg i s p hp v) (mem_univ t)
      exact first.trans (single_le_sum (f:=fun k => ∑s : ZMod (q k),g k s p v)
        (fun k _ => sum_nonneg (fun s _ => nonneg k s p hp v)) (mem_univ i))
    have combine (i : ι) (t : ZMod (q i)) :
        (∑p∈B,∑v∈T i t,g i t p v)=
          if marked Q r f t xs then
            if bad i Q r t xs then load (k:=k) (N:=N) j P (fun _ _ => f) Q r t xs else 0
          else 0 := by
      by_cases hit : marked Q r f t xs
      · by_cases fail : bad i Q r t xs
        · simp only [if_pos hit,if_pos fail,load,if_pos unit,sourceLoad]
          rw [sum_comm]
          refine sum_congr rfl ?_
          intro v hv
          have geometry : v∈sourcePoints (q i) (y N) (M N) V P Q r t := by
            with_reducible exact hv
          simp only [sourcePoints,RationalPointInverse.raw,mem_filter] at geometry
          have num :
              FifthSourceIdealPair.rationalHeight Q r v/1∈pooledNumerators (q i) (y N) (M N) V P :=
            geometry.2.1
          rw [Nat.div_one] at num
          obtain ⟨p,hp,tag⟩ := mem_biUnion.mp num
          rw [sourceWeightValue yp _ _ v xs hp tag,if_pos trivial,sum_eq_single p]
          · have mem : v ∈ T i t := hv
            simp only [g,mem,tag,hit,fail,and_true,if_true,weight,B]
          · intro other ho ne
            have wrong : FifthSourceIdealPair.rationalHeight Q r v∉taggedNumerators (q i) (y N) (M N) V other :=
              fun h => disjoint_left.mp (taggedDisjoint (q:=q i) (M:=M N) (V:=V) yp ho hp ne) h tag
            simp only [g,wrong,false_and,and_false,if_false]
          · exact fun no => (no hp).elim
        · simp [g,hit,fail]
      · simp [g,hit]
    calc
      _ = ∑p∈B,∑_v∈S p,weight p := by
        refine sum_congr rfl (fun p _ => ?_)
        simp [S,weight,B,div_eq_mul_inv]
      _ ≤ ∑p∈B,∑v∈S p,∑i,∑t,g i t p v := sum_le_sum (fun p hp => sum_le_sum (witness p hp))
      _ = ∑p∈B,∑i,∑v∈S p,∑t,g i t p v := sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑i,∑p∈B,∑v∈S p,∑t,g i t p v := sum_comm
      _ = ∑i,∑p∈B,∑t,∑v∈S p,g i t p v := sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))
      _ = ∑i,∑t,∑p∈B,∑v∈S p,g i t p v := sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ ∑i,∑t,∑p∈B,∑v∈T i t,g i t p v := by
        apply sum_le_sum; intro i _
        apply sum_le_sum; intro t _
        apply sum_le_sum; intro p hp
        have extra : (∑v∈S p,g i t p v)≤∑v∈S p∪T i t,g i t p v :=
          sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₁:=S p) (s₂:=T i t)) (fun v _ _ => nonneg i t p hp v)
        refine extra.trans_eq ((sum_subset (Finset.subset_union_right (s₁:=S p) (s₂:=T i t)) (fun v _ hv => ?_)).symm)
        simp only [g,hv,false_and,if_false]
      _ = _ := sum_congr rfl (fun i _ => sum_congr rfl (fun t _ => combine i t))

  · simp [rawLoss,load,unit]

theorem averaged {ι : Type*} [Fintype ι] (u : Sampler) (q : ι→ℕ) [∀i,Fact (q i).Prime]
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop) {k N n P : ℕ} (j : Fin 5)
    (yp : y N≤P) (qQ : ∀Q∈fieldPrimes (M N),∀i,q i<Q)
    (qV : ∀i,q i≤sourceWidth k N j/2) (qN : ∀i,¬q i∣N)
    (τ0 : ∀p∈sourcePrimes P,0≤centre k N j p)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (anchor : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
      FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)) :
    originalLoss u q bad k N n j P f≤∑i,incomingDebit (k:=k) (N:=N) u j P f (bad i) := by
  have onLength (d : ℕ) (f g : List (Option ℤ)→ℝ) (h : ∀xs,xs.length=d → f xs≤g xs) :
      SamplerTransfer.vector u.mean d f≤SamplerTransfer.vector u.mean d g := by
    induction d generalizing f g with
    | zero => exact h [] rfl
    | succ d ih =>
      change u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => f (z::xs)))≤
        u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => g (z::xs)))
      exact u.mono _ _ (fun z => ih _ _ (fun xs hx => h (z::xs) (by simp [hx])))
  calc
    _ ≤ originalMean (M N) (fun Q r => SamplerTransfer.vector u.mean (n+2) (fun xs =>
      ∑i,∑t : ZMod (q i),if marked Q r (f Q r) t xs then
        if bad i Q r t xs then load (k:=k) (N:=N) j P f Q r t xs else 0
      else 0)) := by
        apply originalMono
        intro Q hQ r hr
        apply onLength
        intro xs len
        exact pointwise q bad j hQ hr yp (qQ Q hQ) qV qN τ0 (f Q r) (anchor Q hQ r hr) xs len
    _ = _ := by
      simp_rw [vectorSum]
      rw [originalSum]
      simp_rw [incomingDebit,markedMean,vectorSum]

end LateMainSourceIncidence
set_option linter.hashCommand false in
#print axioms LateMainSourceIncidence.averaged
