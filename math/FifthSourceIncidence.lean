module

public import FifthOwnRawSearch
public import FifthNumericalDebit

@[expose] public section

/-! Astra 6.2. Each lost ordinary source point is charged to an actual
root of its shared field before the original finite draw is averaged. -/
noncomputable section
namespace FifthSourceIncidence
open Finset Filter FifthIncoming FifthIncomingPublic FifthWindowCase
open FifthIncomingNormalization FifthOwnRationalPopulation FifthOwnRawSearch
open scoped Classical BigOperators Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

def pointSlope (q : ℕ) (v : ℕ×ℕ) : ZMod q :=
  (v.1:ZMod q)*(v.2:ZMod q)⁻¹

theorem chargedPoint {N n p q P Q r : ℕ} [Fact q.Prime]
    (hp : p∈sourcePrimes P)
    (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (qQ : q<Q) (qV : q≤V N/2) (qN : ¬q∣N)
    (f : FieldIncidences.Form (n+2)) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    {xs : List (Option ℤ)} (len : xs.length=n+2) {v : ℕ×ℕ}
    (hv : v∈smoothPoints N n p Q r f xs)
    (dv : q∣FieldIncidences.norm (sampledForm Q r f xs) v) :
    let s := pointSlope q v
    marked Q r f s xs ∧ v∈sourcePoints q (y N) (M N) (V N) P Q r s ∧
      FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators q (y N) (M N) (V N) p ∧
      sourcePointTest q (childY N) Q r f s v xs=1 := by
  intro s
  have complete : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra h
    simp only [smoothPoints,if_neg h,Finset.notMem_empty] at hv
  have parts : v∈actualPoints N p Q r ∧
      SmoothIntervals.smooth (childY N)
        (FifthOwnFieldCount.fieldValue n Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) := by
    simpa only [smoothPoints,if_pos complete,mem_filter] using hv
  obtain ⟨hv0,sm0⟩ := parts
  unfold actualPoints at hv0
  have src := by
    with_reducible
      exact @physical (rationalCutoff N) (fieldHeight N) (parentV N) p Q r
        (sourcePrimeData hp).1.pos hQ hr v hv0
  obtain ⟨_,_,_,_,hb,k,hk,eq⟩ := src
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
  have hk' : k∈tagNumerators q (y N) (M N) (V N) p := by
    obtain ⟨h,smooth,_⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨h,smooth,kq⟩
  have height : FifthSourceIdealPair.rationalHeight Q r v=p*k := by
    unfold FifthSourceIdealPair.rationalHeight
    rw [←eq,Nat.add_sub_cancel_left]
  have tag : FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators q (y N) (M N) (V N) p :=
    mem_image.mpr ⟨k,hk',height.symm⟩
  have point : v∈sourcePoints q (y N) (M N) (V N) P Q r s := by
    simp only [points,FifthOwnRationalPopulation.dens,RationalPointInverse.raw,mem_filter] at hv0
    simp only [sourcePoints,RationalPointInverse.raw,mem_filter]
    with_reducible refine ⟨hv0.1,?_,?_,sl⟩
    · change FifthSourceIdealPair.rationalHeight Q r v / 1∈pooledNumerators q (y N) (M N) (V N) P
      rw [Nat.div_one]
      exact mem_biUnion.mpr ⟨p,hp,tag⟩
    · change Q*v.1+1*(FifthSourceIdealPair.rationalHeight Q r v/1)=r*v.2
      simpa only [Nat.div_one,one_mul,height] using eq
  have sm : SmoothIntervals.smooth (childY N) (FieldIncidences.norm (sampledForm Q r f xs) v) := by
    simpa only [FifthOwnFieldCount.fieldValue,←complete,FieldIncidences.norm] using sm0
  have sm' := Nat.mem_smoothNumbers_of_dvd sm (Nat.div_dvd_of_dvd dv)
  have mark : marked Q r f s xs := by
    unfold marked
    exact ⟨adm,nones,root⟩
  with_reducible refine ⟨mark,point,tag,?_⟩
  rw [sourcePointTest,if_pos ⟨nones,root,dv,sm'⟩]

def lostPoints {ι : Type*} (q : ι→ℕ)
    (A : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  (smoothPoints N n p Q r f xs).filter (fun v =>
    ∃i, q i∣FieldIncidences.norm (sampledForm Q r f xs) v ∧ A i Q r (pointSlope (q i) v) xs)

def loss {ι : Type*} (q : ι→ℕ)
    (A : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (N n P Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ :=
  ∑p∈sourcePrimes P, (lostPoints q A N n p Q r f xs).card /
    ((sourcePrimes P).card*threshold N p)

theorem lossEq {ι : Type*} (q : ι→ℕ)
    (A : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (N n P Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    loss q A N n P Q r f xs=(1:ℝ)/(sourcePrimes P).card*
      ∑p∈sourcePrimes P,(lostPoints q A N n p Q r f xs).card/threshold N p := by
  rw [loss,mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases h : ((sourcePrimes P).card:ℝ)=0
  · simp [h]
  by_cases t : threshold N p=0
  · simp [t]
  field_simp [h,t]

theorem lostCard {ι : Type*} (q : ι→ℕ)
    (A : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    ((lostPoints q A N n p Q r f xs).card:ℝ)=
      DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p f) xs -
      ((smoothPoints N n p Q r f xs \ lostPoints q A N n p Q r f xs).card:ℝ) := by
  rw [←smoothCard]
  have sub : lostPoints q A N n p Q r f xs⊆smoothPoints N n p Q r f xs := filter_subset _ _
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
  ring

def incidenceAt (N n q P Q r : ℕ) [NeZero q] (f : FieldIncidences.Form (n+2))
    (A : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) (s : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  if marked Q r f s xs then
    if A Q r s xs then
      sourceLoad (y N) (childY N) (M N) (V N) P (fun _ _ => f)
        (fun Q r _ => sourceWeight q (y N) (M N) (V N) P Q r (threshold N) (fun _ _ _ => True))
        Q r s xs
    else 0
  else 0

private def term (N n q P Q r p : ℕ) [NeZero q] (f : FieldIncidences.Form (n+2))
    (A : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) (s : ZMod q)
    (xs : List (Option ℤ)) (v : ℕ×ℕ) : ℝ :=
  if v∈sourcePoints q (y N) (M N) (V N) P Q r s ∧
      FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators q (y N) (M N) (V N) p ∧
      marked Q r f s xs ∧ A Q r s xs then
    (1/((sourcePrimes P).card*threshold N p))*sourcePointTest q (childY N) Q r f s v xs
  else 0

private theorem termNonneg {N n q P Q r p : ℕ} [NeZero q]
    (f : FieldIncidences.Form (n+2)) (A : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop)
    (s : ZMod q) (xs : List (Option ℤ)) (v : ℕ×ℕ) (τ0 : 0≤threshold N p) :
    0≤term N n q P Q r p f A s xs v := by
  unfold term
  split
  · exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) τ0))
      (sourcePointUnit f s v xs).1
  · exact le_rfl

private theorem extendSum {α : Type*} (S T : Finset α) (g : α→ℝ)
    (g0 : ∀v,0≤g v) (supp : ∀v∉T,g v=0) :
    (∑v∈S,g v)≤∑v∈T,g v := by
  calc
    _ ≤ ∑v∈S∪T,g v := sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₁:=S) (s₂:=T)) (fun v _ _ => g0 v)
    _ = _ := (sum_subset (Finset.subset_union_right (s₁:=S) (s₂:=T)) (fun v _ h => supp v h)).symm

private theorem sumTerm {N n q P Q r : ℕ} [NeZero q]
    (yp : y N≤P)
    (f : FieldIncidences.Form (n+2)) (A : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop)
    (s : ZMod q) (xs : List (Option ℤ)) :
    (∑p∈sourcePrimes P,∑v∈sourcePoints q (y N) (M N) (V N) P Q r s,
      term N n q P Q r p f A s xs v)=incidenceAt N n q P Q r f A s xs := by
  classical
  by_cases mark : marked Q r f s xs
  · by_cases bad : A Q r s xs
    · simp only [incidenceAt,if_pos mark,if_pos bad,sourceLoad]
      rw [sum_comm]
      refine sum_congr rfl (fun v hv => ?_)
      have geometry : v∈sourcePoints q (y N) (M N) (V N) P Q r s := by
        with_reducible exact hv
      simp only [sourcePoints,RationalPointInverse.raw,mem_filter] at geometry
      have num :
          FifthSourceIdealPair.rationalHeight Q r v/1∈pooledNumerators q (y N) (M N) (V N) P :=
        geometry.2.1
      rw [Nat.div_one] at num
      obtain ⟨p,hp,tag⟩ := mem_biUnion.mp num
      rw [sourceWeightValue yp _ _ v xs hp tag,if_pos trivial,sum_eq_single p]
      · simp only [term,hv,tag,mark,bad,and_true,if_true]
      · intro j hj neq
        have notTag : FifthSourceIdealPair.rationalHeight Q r v∉taggedNumerators q (y N) (M N) (V N) j :=
          fun h => Finset.disjoint_left.mp (taggedDisjoint (q:=q) (M:=M N) (V:=V N) yp hj hp neq) h tag
        simp only [term,notTag,false_and,and_false,if_false]
      · exact fun nope => (nope hp).elim
    · simp [incidenceAt,term,mark,bad]
  · simp [incidenceAt,term,mark]

theorem pointwise {ι : Type*} [Fintype ι] (q : ι→ℕ) [∀i,Fact (q i).Prime]
    (A : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    {N n P Q r : ℕ} (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (yp : y N≤P)
    (qQ : ∀i,q i<Q) (qV : ∀i,q i≤V N/2) (qN : ∀i,¬q i∣N)
    (τ0 : ∀p∈sourcePrimes P,0≤threshold N p)
    (f : FieldIncidences.Form (n+2)) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (xs : List (Option ℤ)) (len : xs.length=n+2) :
    loss q A N n P Q r f xs≤∑i,∑s : ZMod (q i),incidenceAt N n (q i) P Q r f (A i) s xs := by
  classical
  let B := sourcePrimes P
  let S := fun p => lostPoints q A N n p Q r f xs
  let w := fun p => (1:ℝ)/(B.card*threshold N p)
  let T := fun i (s : ZMod (q i)) => sourcePoints (q i) (y N) (M N) (V N) P Q r s
  let g := fun i (s : ZMod (q i)) p v => term N n (q i) P Q r p f (A i) s xs v
  have nonneg (i : ι) (s : ZMod (q i)) (p : ℕ) (hp : p∈B) (v : ℕ×ℕ) : 0≤g i s p v :=
    termNonneg f (A i) s xs v (τ0 p hp)
  have one (p : ℕ) (hp : p∈B) (v : ℕ×ℕ) (hv : v∈S p) : w p≤∑i,∑s,g i s p v := by
    simp only [S,lostPoints,mem_filter] at hv
    obtain ⟨pt,i,dv,fail⟩ := hv
    let s := pointSlope (q i) v
    have ch := by
      with_reducible
        exact @chargedPoint N n p (q i) P Q r (inferInstance)
          hp hQ hr (qQ i) (qV i) (qN i) f anchor xs len v pt dv
    obtain ⟨mark,pooled,tag,test⟩ := ch
    have yes : v∈T i s ∧
        FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators (q i) (y N) (M N) (V N) p ∧
        marked Q r f s xs ∧ A i Q r s xs := by
      with_reducible exact ⟨pooled,tag,mark,fail⟩
    have eq : g i s p v=w p := by
      dsimp only [g,term,w,B]
      rw [if_pos yes,test,mul_one]
    rw [←eq]
    have first : g i s p v≤∑t : ZMod (q i),g i t p v :=
      single_le_sum (fun t _ => nonneg i t p hp v) (mem_univ s)
    have second : (∑t : ZMod (q i),g i t p v)≤∑j,∑t : ZMod (q j),g j t p v :=
      single_le_sum (f:=fun j => ∑t : ZMod (q j),g j t p v)
        (fun j _ => sum_nonneg (fun t _ => nonneg j t p hp v)) (mem_univ i)
    exact first.trans second
  calc
    loss q A N n P Q r f xs = ∑p∈B,∑_v∈S p,w p := by
      unfold loss
      refine sum_congr rfl (fun p _ => ?_)
      simp [S,w,B,div_eq_mul_inv]
    _ ≤ ∑p∈B,∑v∈S p,∑i,∑s,g i s p v := sum_le_sum (fun p hp => sum_le_sum (one p hp))
    _ = ∑p∈B,∑i,∑v∈S p,∑s,g i s p v := sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑i,∑p∈B,∑v∈S p,∑s,g i s p v := sum_comm
    _ = ∑i,∑p∈B,∑s,∑v∈S p,g i s p v := sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))
    _ = ∑i,∑s,∑p∈B,∑v∈S p,g i s p v := sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑i,∑s,∑p∈B,∑v∈T i s,g i s p v := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro s _
      apply sum_le_sum; intro p hp
      exact extendSum (S p) (T i s) (g i s p) (nonneg i s p hp) (fun v hv => by
        simp only [T] at hv
        simp only [g,term,hv,false_and,if_false])
    _ = _ := sum_congr rfl (fun i _ => sum_congr rfl (fun s _ => sumTerm yp f (A i) s xs))

def originalLoss {ι : Type*} (u : Sampler) (q : ι→ℕ)
    (A : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (N n P : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) : ℝ :=
  originalMean (M N) (fun Q r => SamplerTransfer.vector u.mean (n+2)
    (loss q A N n P Q r (f Q r)))

def markedIncidence (u : Sampler) (N n q P : ℕ) [NeZero q]
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (A : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) : ℝ :=
  markedMean u (M N) f (fun Q r s xs => if A Q r s xs then
    sourceLoad (y N) (childY N) (M N) (V N) P f
      (fun Q r _ => sourceWeight q (y N) (M N) (V N) P Q r (threshold N) (fun _ _ _ => True))
      Q r s xs else 0)

private theorem vectorLengthMono (u : Sampler) (d : ℕ) (f g : List (Option ℤ)→ℝ)
    (h : ∀xs, xs.length=d → f xs≤g xs) :
    SamplerTransfer.vector u.mean d f≤SamplerTransfer.vector u.mean d g := by
  induction d generalizing f g with
  | zero => exact h [] rfl
  | succ d ih =>
    change u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => f (z::xs)))≤
      u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => g (z::xs)))
    exact u.mono _ _ (fun z => ih _ _ (fun xs hx => h (z::xs) (by simp [hx])))

theorem averaged {ι : Type*} [Fintype ι] (u : Sampler) (q : ι→ℕ) [∀i,Fact (q i).Prime]
    (A : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop) {N n P : ℕ}
    (yp : y N≤P)
    (qQ : ∀Q∈fieldPrimes (M N),∀i,q i<Q) (qV : ∀i,q i≤V N/2) (qN : ∀i,¬q i∣N)
    (τ0 : ∀p∈sourcePrimes P,0≤threshold N p)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (anchor : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
      FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)) :
    originalLoss u q A N n P f≤∑i,markedIncidence u N n (q i) P f (A i) := by
  classical
  calc
    _ ≤ originalMean (M N) (fun Q r => SamplerTransfer.vector u.mean (n+2) (fun xs =>
      ∑i,∑s : ZMod (q i),incidenceAt N n (q i) P Q r (f Q r) (A i) s xs)) := by
        apply originalMono
        intro Q hQ r hr
        apply vectorLengthMono
        intro xs len
        exact pointwise q A hQ hr yp (qQ Q hQ) qV qN τ0 (f Q r) (anchor Q hQ r hr) xs len
    _ = _ := by
      simp_rw [vectorSum]
      rw [originalSum]
      simp only [markedIncidence,markedMean,vectorSum]
      refine sum_congr rfl (fun i _ => congrArg (originalMean (M N)) ?_)
      funext Q r
      refine sum_congr rfl (fun s _ => congrArg (SamplerTransfer.vector u.mean (n+2)) ?_)
      funext xs
      unfold incidenceAt
      rfl

theorem printedGuards (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀P : ℕ,PrintedOctave N P →
      y N≤P ∧ (∀p∈sourcePrimes P,0<threshold N p) ∧
      ∀q : ℕ,q≤childY N →
        (∀Q∈fieldPrimes (M N),q<Q) ∧ q≤V N/2 ∧ q≤FifthOwnSeparated.roughCutoff N := by
  filter_upwards [printedOctaveGuards,firstOctaveUnderParent,normalize rh,FifthOwnSource.shape rh]
    with N bands width norm source
  intro P band
  obtain ⟨yp,vp,mP,hn⟩ := bands P band
  obtain ⟨p,hp⟩ := hn
  have oneY : 1≤childY N := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have oneV : 1≤V N := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  refine ⟨yp,fun t ht => ((norm P 1 band (by decide) oneY oneV ⟨p,hp⟩).2.2.1 t ht).1,?_⟩
  intro q qy
  have qv := qy.trans width
  have qp := (qv.trans (Nat.div_le_self _ _)).trans vp
  exact ⟨fun Q hQ => (qp.trans (Nat.le_trans (Nat.le_add_right P P) (by
    simpa only [two_mul] using mP))).trans_lt (fieldPrimeData hQ).2.1,qv,
      (qp.trans (sourcePrimeData hp).2.1.le).trans (source p (printedTag band hp)).2.2.1⟩

abbrev Children (N : ℕ) := FifthActiveRational.Active N ⊕ FifthIncomingAllPrimes.Incoming N

def childPrime {N : ℕ} : Children N→ℕ
  | .inl q => q.val
  | .inr q => q.val

theorem childPrimeData {N : ℕ} (i : Children N) : (childPrime i).Prime ∧ childPrime i≤childY N := by
  cases i with
  | inl q => exact ⟨(FifthActiveRational.activeData q).1,(FifthActiveRational.activeData q).2.2⟩
  | inr q => exact ⟨(FifthIncomingAllPrimes.incomingData q).1,(FifthIncomingAllPrimes.incomingData q).2.2⟩

def childBad (C : ℝ) (N n : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :
    (i : Children N)→ℕ→ℕ→ZMod (childPrime i)→List (Option ℤ)→Prop
  | .inl q => FifthIncomingRough.bad C N n q.val f
  | .inr q => fun _ _ _ _ => NumericalPrimeBands.bad q.val

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop, ∀ P n : ℕ, PrintedOctave N P → n+2=mainDegree N →
      (∀ l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      originalLoss (originalSampler N large sp) childPrime (childBad C N n base.form) N n P base.form≤
        Real.exp (-(27*ShortDescent.rate N))+
          FifthNumericalDebit.coefficient N*(65536/(1-NumericalPrimeBands.ratio))*Real.exp (-(IntegerInputScales.H N)/8) := by
  obtain ⟨C,C0,active⟩ := FifthActiveDebit.original rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [active,FifthNumericalDebit.original rh grh,printedGuards rh] with N active numeric guards
  intro P n band deg rough F monic irr fd base large sp
  letI : ∀i : Children N,Fact (childPrime i).Prime := fun i => ⟨(childPrimeData i).1⟩
  obtain ⟨yp,τ,each⟩ := guards P band
  have qQ (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (i : Children N) : childPrime i<Q :=
    (each _ (childPrimeData i).2).1 Q hQ
  have qV (i : Children N) : childPrime i≤V N/2 := (each _ (childPrimeData i).2).2.1
  have qN (i : Children N) : ¬childPrime i∣N :=
    rough _ (childPrimeData i).1 (each _ (childPrimeData i).2).2.2
  have anchor Q hQ r hr : FieldIncidences.evaluation (base.form Q r) (r,Q)=(N:ℤ) :=
    (base.valid Q hQ r hr).2.2.2.1
  have t := averaged (originalSampler N large sp) childPrime (childBad C N n base.form)
    yp qQ qV qN (fun p hp => (τ p hp).le) base.form anchor
  rw [Fintype.sum_sum_type] at t
  exact t.trans (add_le_add
    (active P n band deg rough F monic irr fd base large sp (fun _ _ _ _ _ _ _ => True))
    (numeric P n band deg rough F monic irr fd base large sp (fun _ _ _ _ _ _ _ => True)))

theorem originalCap (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop, ∀ P n : ℕ, PrintedOctave N P → n+2=mainDegree N →
      (∀ l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      originalLoss (originalSampler N large sp) childPrime (childBad C N n base.form) N n P base.form≤
        Real.exp (-(26*ShortDescent.rate N)) := by
  obtain ⟨C,C0,loss⟩ := original rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [loss,FifthNumericalDebit.totalPrice] with N loss price
  intro P n band degree rough F monic irr fd base large sp
  exact (loss P n band degree rough F monic irr fd base large sp).trans price

end FifthSourceIncidence

#print axioms FifthSourceIncidence.chargedPoint
#print axioms FifthSourceIncidence.pointwise
#print axioms FifthSourceIncidence.averaged
#print axioms FifthSourceIncidence.original
#print axioms FifthSourceIncidence.originalCap
