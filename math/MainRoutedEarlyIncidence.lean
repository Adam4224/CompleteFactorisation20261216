module

public import MainRoutedEarlyNormalization
public import MainRoutedRaw
public import FifthSourceIncidence

@[expose] public section

/-! Astra 6.2. A lost smooth point in the actual routed raw search
contributes to the appropriate root and tag on the shared tape. -/
noncomputable section
namespace MainRoutedEarlyIncidence

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open MainRoutedEarlyNormalization
open FifthIncomingNormalization (M y)
open FifthSourceIncidence (pointSlope)
open scoped Classical Topology BigOperators

set_option maxRecDepth 13000
set_option maxHeartbeats 6800000

theorem chargedPoint {N n p q P Q r : ℕ} [Fact q.Prime] (j : Fin 5)
    (hp : p∈sourcePrimes P) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (qQ : q<Q) (qV : q≤sourceWidth N j/2) (qN : ¬q∣N)
    (f : FieldIncidences.Form (n+2)) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    {xs : List (Option ℤ)} (len : xs.length=n+2) {v : ℕ×ℕ}
    (hv : v∈MainRoutedRaw.ordinaryPoints N n j p Q r f xs)
    (dv : q∣FieldIncidences.norm (sampledForm Q r f xs) v) :
    let s := pointSlope q v
    let V := sourceWidth N j
    marked Q r f s xs ∧ v∈sourcePoints q (y N) (M N) V P Q r s ∧
      FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators q (y N) (M N) V p ∧
      sourcePointTest q (childCeiling N j) Q r f s v xs=1 := by
  intro s V
  have complete : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra h
    simp only [MainRoutedRaw.ordinaryPoints,if_neg h,Finset.notMem_empty] at hv
  have parts : v∈MainRoutedRaw.rationalPoints N j p Q r ∧
      SmoothIntervals.smooth (childCeiling N j)
        (FifthOwnFieldCount.fieldValue n Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) := by
    simpa only [MainRoutedRaw.ordinaryPoints,if_pos complete,mem_filter] using hv
  obtain ⟨rv,sm0⟩ := parts
  change v∈points (rationalCutoff N) (fieldHeight N) V p Q r at rv
  have phys := by
    with_reducible
      exact @physical (rationalCutoff N) (fieldHeight N) V p Q r
        (sourcePrimeData hp).1.pos hQ hr v rv
  obtain ⟨_,_,_,_,hb,k,hk,eq⟩ := phys
  have bq := primeCoprime Fact.out (denominatorData hb).1 (qV.trans_lt (denominatorData hb).2.1)
  have qq := primeCoprime Fact.out (fieldPrimeData hQ).1 qQ
  have root : FieldIncidences.isRoot (sampledForm Q r f xs) q s.val :=
    (FieldIncidences.rootAtSlope _ v bq.symm).mp dv
  have adm := completedRootAdmissible f qq.symm qN anchor s xs len root
  have nones : none∉xs := by
    rw [complete]
    intro h
    obtain ⟨i,e⟩ := List.mem_ofFn.mp h
    exact Option.some_ne_none _ e
  have b0 : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr bq.symm).ne_zero
  have sl : (v.1:ZMod q)=s*(v.2:ZMod q) := by
    change (v.1:ZMod q)=((v.1:ZMod q)*(v.2:ZMod q)⁻¹)*(v.2:ZMod q)
    rw [mul_assoc,ZMod.inv_mul_of_unit _ (isUnit_iff_ne_zero.mpr b0),mul_one]
  have kq : k.Coprime q := by
    apply Nat.Coprime.symm
    apply (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
    intro kd
    have kz := (ZMod.natCast_eq_zero_iff k q).mpr kd
    have e := congrArg (fun a : ℕ => (a:ZMod q)) eq
    push_cast at e
    rw [kz,mul_zero,add_zero,sl,←mul_assoc] at e
    exact adm (mul_right_cancel₀ b0 e.symm)
  have hk' : k∈tagNumerators q (y N) (M N) V p := by
    obtain ⟨h,smooth,_⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨h,smooth,kq⟩
  have height : FifthSourceIdealPair.rationalHeight Q r v=p*k := by
    unfold FifthSourceIdealPair.rationalHeight
    rw [←eq,Nat.add_sub_cancel_left]
  have tag : FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators q (y N) (M N) V p :=
    mem_image.mpr ⟨k,hk',height.symm⟩
  have point : v∈sourcePoints q (y N) (M N) V P Q r s := by
    simp only [MainRoutedRaw.rationalPoints,points,FifthOwnRationalPopulation.dens,RationalPointInverse.raw,mem_filter] at rv
    simp only [sourcePoints,RationalPointInverse.raw,mem_filter]
    with_reducible refine ⟨rv.1,?_,?_,sl⟩
    · change FifthSourceIdealPair.rationalHeight Q r v / 1∈pooledNumerators q (y N) (M N) V P
      rw [Nat.div_one]
      exact mem_biUnion.mpr ⟨p,hp,tag⟩
    · change Q*v.1+1*(FifthSourceIdealPair.rationalHeight Q r v/1)=r*v.2
      simpa only [Nat.div_one,one_mul,height] using eq
  have sm : SmoothIntervals.smooth (childCeiling N j) (FieldIncidences.norm (sampledForm Q r f xs) v) := by
    simpa only [FifthOwnFieldCount.fieldValue,←complete,FieldIncidences.norm] using sm0
  have sm' := Nat.mem_smoothNumbers_of_dvd sm (Nat.div_dvd_of_dvd dv)
  have mark : marked Q r f s xs := by
    unfold marked
    exact ⟨adm,nones,root⟩
  with_reducible refine ⟨mark,point,tag,?_⟩
  rw [sourcePointTest,if_pos ⟨nones,root,dv,sm'⟩]

#print axioms MainRoutedEarlyIncidence.chargedPoint

def lostPoints {ι : Type*} (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (N n : ℕ) (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  (MainRoutedRaw.ordinaryPoints N n j p Q r f xs).filter (fun v =>
    ∃i, q i∣FieldIncidences.norm (sampledForm Q r f xs) v ∧ bad i Q r (pointSlope (q i) v) xs)

def rawLoss {ι : Type*} (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (N n : ℕ) (j : Fin 5) (P Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ :=
  ∑p∈sourcePrimes P, (lostPoints q bad N n j p Q r f xs).card/((sourcePrimes P).card*threshold N j p)

def load {N n q : ℕ} [NeZero q] (j : Fin 5) (P : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :
    ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ :=
  sourceLoad (y N) (childCeiling N j) (M N) (sourceWidth N j) P f
    (fun Q r _ => sourceWeight q (y N) (M N) (sourceWidth N j) P Q r
      (threshold N j) (fun _ _ _ => True))

def originalLoss {ι : Type*} (u : Sampler) (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (N n : ℕ) (j : Fin 5) (P : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) : ℝ :=
  originalMean (M N) (fun Q r => SamplerTransfer.vector u.mean (n+2)
    (rawLoss q bad N n j P Q r (f Q r)))

def incomingDebit {N n q : ℕ} [NeZero q] (u : Sampler) (j : Fin 5) (P : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) : ℝ :=
  markedMean u (M N) f (fun Q r t xs => if bad Q r t xs then load (N:=N) j P f Q r t xs else 0)

theorem pointwise {ι : Type*} [Fintype ι] (q : ι→ℕ) [∀i,Fact (q i).Prime]
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    {N n P Q r : ℕ} (j : Fin 5) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (yp : y N≤P) (qQ : ∀i,q i<Q) (qV : ∀i,q i≤sourceWidth N j/2) (qN : ∀i,¬q i∣N)
    (τ0 : ∀p∈sourcePrimes P,0≤threshold N j p)
    (f : FieldIncidences.Form (n+2)) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (xs : List (Option ℤ)) (len : xs.length=n+2) :
    rawLoss q bad N n j P Q r f xs≤∑i,∑t : ZMod (q i),
      if marked Q r f t xs then
        if bad i Q r t xs then load (N:=N) j P (fun _ _ => f) Q r t xs else 0
      else 0 := by
  let V := sourceWidth N j
  let B := sourcePrimes P
  let S := fun p => lostPoints q bad N n j p Q r f xs
  let weight (p : ℕ) := (1:ℝ)/(B.card*threshold N j p)
  let T := fun i (t : ZMod (q i)) => sourcePoints (q i) (y N) (M N) V P Q r t
  let g := fun i (t : ZMod (q i)) p v =>
    if v∈T i t ∧ FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators (q i) (y N) (M N) V p ∧
      marked Q r f t xs ∧ bad i Q r t xs then
      weight p*sourcePointTest (q i) (childCeiling N j) Q r f t v xs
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
        exact @chargedPoint N n p (q i) P Q r (inferInstance) j hp hQ hr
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
          if bad i Q r t xs then load (N:=N) j P (fun _ _ => f) Q r t xs else 0
        else 0 := by
    by_cases hit : marked Q r f t xs
    · by_cases fail : bad i Q r t xs
      · simp only [if_pos hit,if_pos fail,load,sourceLoad]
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
        · have hvT : v∈T i t := hv
          simp only [g,hvT,tag,hit,fail,and_true,if_true,weight,B]
        · intro other ho ne
          have wrong : FifthSourceIdealPair.rationalHeight Q r v∉taggedNumerators (q i) (y N) (M N) V other :=
            fun h => disjoint_left.mp (taggedDisjoint (q:=q i) (M:=M N) (V:=V) yp ho hp ne) h tag
          simp only [g,wrong,false_and,and_false,if_false]
        · exact fun no => (no hp).elim
      · simp [g,hit,fail]
    · simp [g,hit]
  calc
    _ = ∑p∈B,∑_v∈S p,weight p := by
      unfold rawLoss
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
        sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₁ := S p) (s₂ := T i t)) (fun v _ _ => nonneg i t p hp v)
      refine extra.trans_eq ((sum_subset (Finset.subset_union_right (s₁ := S p) (s₂ := T i t)) (fun v _ hv => ?_)).symm)
      simp only [g,hv,false_and,if_false]
    _ = _ := sum_congr rfl (fun i _ => sum_congr rfl (fun t _ => combine i t))

theorem averaged {ι : Type*} [Fintype ι] (u : Sampler) (q : ι→ℕ) [∀i,Fact (q i).Prime]
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop) {N n P : ℕ} (j : Fin 5)
    (yp : y N≤P) (qQ : ∀Q∈fieldPrimes (M N),∀i,q i<Q)
    (qV : ∀i,q i≤sourceWidth N j/2) (qN : ∀i,¬q i∣N)
    (τ0 : ∀p∈sourcePrimes P,0≤threshold N j p)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (anchor : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
      FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)) :
    originalLoss u q bad N n j P f≤∑i,incomingDebit (N:=N) u j P f (bad i) := by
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
        if bad i Q r t xs then load (N:=N) j P f Q r t xs else 0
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

#print axioms MainRoutedEarlyIncidence.averaged
end MainRoutedEarlyIncidence
