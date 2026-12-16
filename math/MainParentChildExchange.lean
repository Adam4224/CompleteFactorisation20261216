module

public import MainPrintedParentDebit
public import MainReciprocalChildSum
public import MainRoutedMarked

@[expose] public section

/-! Astra 6.2. Exchange actual parent losses for actual incoming
incidences on the original public field of the internal main step. -/
noncomputable section
namespace MainParentChildExchange

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainLocalCount
open FifthIncomingPublic MainSelectedBand MainNativeBandCalibration MainReciprocalChildSum
open MainParentChildIncidences OriginalSignedRootTape
open scoped Classical Topology BigOperators

set_option maxHeartbeats 5800000
set_option maxRecDepth 12000

abbrev ParentPrime (k : ℕ) := {p : ℕ // p∈parentBand k}

local instance parentPrime {k : ℕ} (p : ParentPrime k) : Fact p.val.Prime :=
  ⟨(mem_filter.mp p.property).2⟩

local instance childPrime {N e : ℕ} {θ : ℝ} (q : ChildPrime N e θ) : Fact q.val.Prime :=
  ⟨(childData q).1⟩

local instance parentNonzero {k : ℕ} (p : ParentPrime k) : NeZero p.val :=
  ⟨(parentPrime p).out.ne_zero⟩

local instance childNonzero {N e : ℕ} {θ : ℝ} (q : ChildPrime N e θ) : NeZero q.val :=
  ⟨(childPrime q).out.ne_zero⟩

def parentResidues {k : ℕ} (p : ParentPrime k) : Finset (ZMod p.val) :=
  letI : NeZero p.val := parentNonzero p
  univ

def childResidues {N e : ℕ} {θ : ℝ} (q : ChildPrime N e θ) : Finset (ZMod q.val) :=
  letI : NeZero q.val := childNonzero q
  univ

def chargeConstant : ℝ :=
  4/(OriginalMainScalarObservation.scalarConstant (1/512)/(2*AuxiliaryOuterBand.factor 1))

def childBadNat {N e : ℕ} {θ : ℝ}
    (bad : (q : ChildPrime N e θ)→MarkFunction q.val Prop)
    (Q r : ℕ) (xs : List (Option ℤ)) (q t : ℕ) : Prop :=
  if h : q∈childPrimes N e θ then bad ⟨q,h⟩ Q r (t:ZMod q) xs else False

def parentMean {N n e p : ℕ} (θ : ℝ) (A : BaseFamily N n) (Q r : ℕ) (s : ZMod p) : ℝ :=
  let R := FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) s
  let Z := MainOriginalFibreMoment.hits (e:=e) N θ A .ordinary Q r s
  finiteMean N.size (ShortScorePhysicalWidth.sigma N) R Z

def own {N n e p : ℕ} [NeZero p] (θ : ℝ) (A : BaseFamily N n)
    (intrinsic : MarkFunction p Prop) : MarkFunction p Prop := fun Q r s xs =>
  let μ := parentMean (e:=e) θ A Q r s
  let Z := MainOriginalFibreMoment.hits (e:=e) N θ A .ordinary Q r s
  intrinsic Q r s xs ∨ MainMarkedGridException.bad N e p Q r s ∨
    μ/2 < |Z (PhysicalFiniteSampler.decode (n+2) xs)-μ|

def fails {N n e p : ℕ} [NeZero p] (θ : ℝ) (A : BaseFamily N n)
    (bad : (q : ChildPrime N e θ)→MarkFunction q.val Prop)
    (intrinsic : MarkFunction p Prop) : MarkFunction p Prop := fun Q r s xs =>
  let S := carrier (y N) (M N) (internalWidth N e) Q r
  let F := tapeForm Q r (fieldForm A Q r) xs
  own (e:=e) θ A intrinsic Q r s xs ∨
    ((DescendantRecurrence.clean F S (2^next N e θ) p s.val (childPrimes N e θ)
      (childBadNat bad Q r xs)).card:ℝ)<parentMean (e:=e) θ A Q r s/4

private theorem rangeSum (q : ℕ) [NeZero q] (g : ZMod q→ℝ) :
    (∑t∈range q,g (t:ZMod q))=∑s : ZMod q,g s := by
  refine sum_bij (s:=range q) (t:=univ) (f:=fun t => g (t:ZMod q)) (g:=g)
    (fun t _ => (t:ZMod q)) ?_ ?_ ?_ ?_
  · intro _ _
    exact mem_univ _
  · intro a ha b hb eq
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),ZMod.val_natCast_of_lt (mem_range.mp hb)]
      using congrArg ZMod.val eq
  · intro s _
    exact ⟨s.val,mem_range.mpr (ZMod.val_lt s),ZMod.natCast_zmod_val s⟩
  · intros
    rfl

/-- Every positive occurrence of a child under a marked parent has
the complete original child mark, including its affine admissibility. -/
theorem completeChildMark {n p q Q r N : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ)) (y : ℕ)
    (s : ZMod p) (t : ZMod q) (xs : List (Option ℤ))
    (len : xs.length=n+2) (mp : marked Q r f s xs)
    (Qq : Q.Coprime q) (Nq : ¬q∣N) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (positive : 0<FieldIncidences.X (tapeForm Q r f xs) S y p s.val q t.val) :
    marked Q r f t xs := by
  let F := tapeForm Q r f xs
  obtain ⟨v,hv⟩ := card_pos.mp positive
  obtain ⟨parent,child⟩ := mem_filter.mp hv
  have each := (mem_filter.mp (mem_filter.mp parent).1).2
  have dvd := (FieldIncidences.parentChild each.2.1 child.2.2 each.2.2).1
  have root : FieldIncidences.isRoot F q t.val :=
    child.2.1 ▸ (FieldIncidences.rootAtSlope F v child.1).mp dvd
  have eq : F=sampledForm Q r f xs := onMark f s xs len mp
  rw [eq] at root
  exact ⟨completedRootAdmissible f Qq Nq anchor t xs len root,mp.2.1,root⟩

private theorem coeffNonneg (N e p : ℕ) (θ : ℝ) : 0≤MainReciprocalChildDebit.coeff N e θ p := by
  have m0 : 0≤population N e p :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have r0 : 0≤reference N e p θ :=
    PhysicalPointTest.refNonneg (.ordinary (e:=next N e θ)) ⌊MainNativeBandCalibration.anchor N e p⌋₊
      (M N*internalWidth N e)
  exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg m0 r0))

private theorem parentSum (k : ℕ) (g : ℕ→ℕ→ℝ) :
    (∑p : ParentPrime k,∑s∈parentResidues p,g p.val s.val)=
      ∑p∈parentBand k,∑t∈range p,g p t := by
  rw [show (univ : Finset (ParentPrime k))=(parentBand k).attach from Finset.univ_eq_attach (parentBand k)]
  rw [←sum_attach (parentBand k) (fun p => ∑s∈range p,g p s)]
  apply sum_congr rfl
  intro p _
  letI : NeZero p.val := parentNonzero p
  rw [parentResidues,←rangeSum]
  apply sum_congr rfl
  intro s hs
  rw [ZMod.val_natCast_of_lt (mem_range.mp hs)]

private theorem countAll {N n e q : ℕ} (θ : ℝ) (A : BaseFamily N n)
    (k : ℕ) (a : ℕ→ℝ) (Q r : ℕ) (t : ZMod q) (xs : List (Option ℤ)) :
    MainParentChildIncidences.count (e:=e) N θ A (2^k) a (fun _ _ _ _ _ => True) Q r t xs =
      ∑p∈parentBand k,∑s∈range p,a p*
        (FieldIncidences.X (tapeForm Q r (fieldForm A Q r) xs)
          (carrier (y N) (M N) (internalWidth N e) Q r) (2^next N e θ) p s q t.val:ℝ) := by
  simp only [MainParentChildIncidences.count,parentBand,Finset.filter_true]

private theorem swapNested {ι α : Type*} {β : α→Type*}
    [Fintype α] (S : Finset ι) (T : ∀a,Finset (β a)) (g : ι→(a : α)→β a→ℝ) :
    (∑i∈S,∑a,∑b∈T a,g i a b)=∑a,∑b∈T a,∑i∈S,g i a b := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_comm

/-- The raw loss of each marked parent, summed over the actual complete
parent bands and inherited child labels on this same tape. -/
theorem exchange {N n e : ℕ} (θ : ℝ) (A : BaseFamily N n) (J : Finset ℕ)
    (bad : (q : ChildPrime N e θ)→MarkFunction q.val Prop)
    (Q r : ℕ) (xs : List (Option ℤ)) (len : xs.length=n+2)
    (Qq : ∀q : ChildPrime N e θ,Q.Coprime q.val)
    (Nq : ∀q : ChildPrime N e θ,¬q.val∣N)
    (anchor : FieldIncidences.evaluation (fieldForm A Q r) (r,Q)=(N:ℤ)) :
    let f := fieldForm A Q r
    let F := tapeForm Q r f xs
    let S := carrier (y N) (M N) (internalWidth N e) Q r
    let X := fun p s q t => (FieldIncidences.X F S (2^next N e θ) p s q t:ℝ)
    (∑k∈J,∑p : ParentPrime k,∑s∈parentResidues p,
      if marked Q r f s xs then
        MainReciprocalChildDebit.coeff N e θ p.val*
          (∑q∈childPrimes N e θ,∑t∈range q,
            if childBadNat bad Q r xs q t then X p.val s.val q t else 0)
      else 0)≤
    ∑q : ChildPrime N e θ, ∑t∈childResidues q,
      if marked Q r f t xs then
        if bad q Q r t xs then
          MainReciprocalChildDebit.incoming (e:=e) N θ A J (fun _ _ _ _ _ _ => True) Q r t xs else 0
      else 0 := by
  intro f F S X
  let a := MainReciprocalChildDebit.coeff N e θ
  let U (p : ℕ) (s : ZMod p) (q : ChildPrime N e θ) (t : ZMod q.val) :=
    if marked Q r f s xs then
      if bad q Q r t xs then a p*X p s.val q.val t.val else 0
    else 0
  have convert (p : ℕ) (s : ZMod p) :
      (∑q∈childPrimes N e θ,∑t∈range q,
        if childBadNat bad Q r xs q t then X p s.val q t else 0)=
      ∑q : ChildPrime N e θ,∑t∈childResidues q,if bad q Q r t xs then X p s.val q.val t.val else 0 := by
    rw [show (univ : Finset (ChildPrime N e θ))=(childPrimes N e θ).attach
      from Finset.univ_eq_attach (childPrimes N e θ)]
    rw [←sum_attach (childPrimes N e θ) (fun q => ∑t∈range q,
      if childBadNat bad Q r xs q t then X p s.val q t else 0)]
    apply sum_congr rfl
    intro q _
    letI : NeZero q.val := childNonzero q
    rw [childResidues,←rangeSum]
    apply sum_congr rfl
    intro t ht
    rw [ZMod.val_natCast_of_lt (mem_range.mp ht)]
    simp only [childBadNat,dif_pos q.property]
  have shape (p : ℕ) (s : ZMod p) :
      (if marked Q r f s xs then a p*
        (∑q∈childPrimes N e θ,∑t∈range q,
          if childBadNat bad Q r xs q t then X p s.val q t else 0) else 0)=
      ∑q : ChildPrime N e θ,∑t∈childResidues q,U p s q t := by
    by_cases m : marked Q r f s xs
    · rw [if_pos m,convert,mul_sum]
      simp_rw [U,if_pos m,mul_sum,mul_ite,mul_zero]
    · simp [U,m]
  dsimp only [a] at shape
  simp_rw [shape]
  have commute :
      (∑k∈J,∑p : ParentPrime k,∑s∈parentResidues p,∑q : ChildPrime N e θ,∑t∈childResidues q,
        U p.val s q t)=
      ∑q : ChildPrime N e θ,∑t∈childResidues q,∑k∈J,∑p : ParentPrime k,∑s∈parentResidues p,U p.val s q t := by
    calc
      _ = ∑k∈J,∑p : ParentPrime k,∑q : ChildPrime N e θ,∑t∈childResidues q,∑s∈parentResidues p,U p.val s q t :=
        sum_congr rfl (fun _ _ => sum_congr rfl (fun p _ => swapNested (parentResidues p) childResidues
          (fun s q t => U p.val s q t)))
      _ = ∑k∈J,∑q : ChildPrime N e θ,∑t∈childResidues q,∑p : ParentPrime k,∑s∈parentResidues p,U p.val s q t :=
        sum_congr rfl (fun k _ => swapNested (α:=ChildPrime N e θ) (β:=fun q => ZMod q.val)
          (univ : Finset (ParentPrime k)) childResidues (fun p q t => ∑s∈parentResidues p,U p.val s q t))
      _ = _ := swapNested J childResidues (fun k q t => ∑p : ParentPrime k,∑s∈parentResidues p,U p.val s q t)
  rw [commute]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro t _
  have individual (k : ℕ) (p : ParentPrime k) (s : ZMod p.val) :
      U p.val s q t≤ if marked Q r f t xs then if bad q Q r t xs then
        a p.val*X p.val s.val q.val t.val else 0 else 0 := by
    by_cases m : marked Q r f s xs
    · by_cases ht : marked Q r f t xs
      · simp only [U,if_pos m,if_pos ht,le_refl]
      · have z : X p.val s.val q.val t.val=0 := by
          by_contra h
          have pos := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h)
          exact ht (completeChildMark f S (2^next N e θ) s t xs len m (Qq q) (Nq q) anchor
            (Nat.cast_pos.mp pos))
        simp only [U,if_pos m,if_neg ht,z,mul_zero,ite_self,le_refl]
    · simp only [U,if_neg m]
      split
      · split
        · exact mul_nonneg (coeffNonneg N e p.val θ) (Nat.cast_nonneg _)
        · exact le_rfl
      · exact le_rfl
  apply (sum_le_sum (fun k _ => sum_le_sum (fun p _ => sum_le_sum (fun s _ => individual k p s)))).trans_eq
  by_cases m : marked Q r f t xs
  · by_cases h : bad q Q r t xs
    · simp only [if_pos m,if_pos h]
      unfold MainReciprocalChildDebit.incoming
      apply sum_congr rfl
      intro k _
      rw [countAll]
      exact parentSum k (fun p s => a p*X p s q.val t.val)
    · simp only [if_pos m,if_neg h,sum_const_zero]
  · simp only [if_neg m,sum_const_zero]

private theorem vectorMonoLength (u : Sampler) (d : ℕ) (f g : List (Option ℤ)→ℝ)
    (h : ∀xs, xs.length=d → f xs≤g xs) :
    SamplerTransfer.vector u.mean d f≤SamplerTransfer.vector u.mean d g := by
  induction d generalizing f g with
  | zero => exact h [] rfl
  | succ d ih =>
    change u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => f (z::xs)))≤
      u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => g (z::xs)))
    exact u.mono _ _ (fun z => ih _ _ (fun xs hx => h (z::xs) (by simp [hx])))

private theorem vectorAdd (u : Sampler) (d : ℕ) (f g : List (Option ℤ)→ℝ) :
    SamplerTransfer.vector u.mean d (fun xs => f xs+g xs)=
      SamplerTransfer.vector u.mean d f+SamplerTransfer.vector u.mean d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    change u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => f (z::xs)+g (z::xs)))=_
    simp_rw [ih]
    exact FifthWindowCase.drawAdd _ _ _ _ _ _

/-- One native step of the same-field recurrence. Parent failures are
measured at the realized ordinary mean, each with its reciprocal prime
weight. The intrinsic and child predicates use the original field tape. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n e : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
      (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      let θ := printedTheta N e
      ∀J : Finset ℕ,J⊆valid N e θ →
      ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let u := originalSampler N large sp
      let f := fieldForm A
      ∀ (bad : (q : ChildPrime N e θ)→MarkFunction q.val Prop)
        (intrinsic : (k : ℕ)→(p : ParentPrime k)→MarkFunction p.val Prop),
      let direct := ∑k∈J,∑p : ParentPrime k,
        letI : NeZero p.val := parentNonzero p
        markedMean (q:=p.val) u (M N) f (fun Q r s xs =>
          if own (e:=e) θ A (intrinsic k p) Q r s xs then 1/(p.val:ℝ) else 0)
      let failed := ∑k∈J,∑p : ParentPrime k,
        letI : NeZero p.val := parentNonzero p
        markedMean (q:=p.val) u (M N) f (fun Q r s xs =>
          if fails (e:=e) θ A bad (intrinsic k p) Q r s xs then 1/(p.val:ℝ) else 0)
      let E := ∑q : ChildPrime N e θ,
        letI : NeZero q.val := childNonzero q
        (markedMean (q:=q.val) u (M N) f (fun Q r s xs => if bad q Q r s xs then 1 else 0))/(q.val:ℝ)
      failed≤direct+chargeConstant*((D N)^(17135:ℝ)*E+(D N)^(137:ℝ)*(D N)^(-(7/2:ℝ)*B N)) := by
  filter_upwards [MainPrintedParentDebit.original rh grh,MainReciprocalChildSum.original rh grh,
    MainRoutedMarked.initialStep,MainRoutedMarked.earlyDecreases,MainInternalRationalLaw.guards,
    FifthOwnSource.prices,printedStep] with N parent children initial dec guards src step
  intro n e deg elo ehi rough θ J subJ A large sp u f bad intrinsic direct failed E
  have cut := (step e elo ehi).2.2.1
  have top : firstBits N≤topBits N := by
    rw [←initial]
    exact dec 0 (by decide)
  have rough' (p : ℕ) (pp : p.Prime) (py : p≤y N) : ¬p∣N :=
    rough p pp (py.trans src.2.1)
  have indices (k : ℕ) (hk : k∈J) (p : ParentPrime k) :
      2^baseBits N≤p.val ∧ p.val≤2^e := by
    have ver : k∈Ico (next N e θ) e := subJ hk
    have lo := Nat.pow_le_pow_right (by decide : 0<2)
      ((le_max_left _ _ : baseBits N≤next N e θ).trans (mem_Ico.mp ver).1)
    have hi : 2*2^k≤2^e := by
      rw [mul_comm (2:ℕ),←pow_succ]
      exact Nat.pow_le_pow_right (by decide) (mem_Ico.mp ver).2
    have mem := (mem_Ioc.mp (mem_filter.mp p.property).1)
    exact ⟨lo.trans mem.1.le,mem.2.trans hi⟩
  let L := fun Q r xs => ∑k∈J,∑p : ParentPrime k,∑s∈parentResidues p,
    if marked Q r (f Q r) s xs then
      if @fails N n e p.val (parentNonzero p) θ A bad (intrinsic k p) Q r s xs then 1/(p.val:ℝ) else 0
    else 0
  let O := fun Q r xs => ∑k∈J,∑p : ParentPrime k,∑s∈parentResidues p,
    if marked Q r (f Q r) s xs then
      if @own N n e p.val (parentNonzero p) θ A (intrinsic k p) Q r s xs then 1/(p.val:ℝ) else 0
    else 0
  let I := fun Q r xs => ∑q : ChildPrime N e θ,∑t∈childResidues q,
    if marked Q r (f Q r) t xs then
      if bad q Q r t xs then
        MainReciprocalChildDebit.incoming (e:=e) N θ A J (fun _ _ _ _ _ _ => True) Q r t xs else 0
    else 0
  have c0 : 0≤chargeConstant := by
    unfold chargeConstant OriginalMainScalarObservation.scalarConstant
    exact div_nonneg (by norm_num) (div_nonneg
      (div_nonneg (mul_nonneg (exp_pos _).le (by norm_num)) (by norm_num))
      (mul_nonneg (by norm_num) ((exp_pos _).le.trans (le_max_left _ _))))
  have point (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (xs : List (Option ℤ)) (len : xs.length=n+2) : L Q r xs≤O Q r xs+chargeConstant*I Q r xs := by
    let F := tapeForm Q r (f Q r) xs
    let S := carrier (y N) (M N) (internalWidth N e) Q r
    let debt (p : ℕ) (s : ZMod p) :=
      MainReciprocalChildDebit.coeff N e θ p*
        (∑q∈childPrimes N e θ,∑t∈range q,if childBadNat bad Q r xs q t then
          (FieldIncidences.X F S (2^next N e θ) p s.val q t:ℝ) else 0)
    have atParent (k : ℕ) (hk : k∈J) (p : ParentPrime k) (s : ZMod p.val) :
        (if marked Q r (f Q r) s xs then
          if @fails N n e p.val (parentNonzero p) θ A bad (intrinsic k p) Q r s xs then 1/(p.val:ℝ) else 0 else 0)≤
        (if marked Q r (f Q r) s xs then
          if @own N n e p.val (parentNonzero p) θ A (intrinsic k p) Q r s xs then 1/(p.val:ℝ) else 0 else 0)+
            chargeConstant*(if marked Q r (f Q r) s xs then debt p.val s else 0) := by
      by_cases mark : marked Q r (f Q r) s xs
      · simp only [if_pos mark]
        have pB := indices k hk p
        have d := parent n e p.val deg elo ehi (parentPrime p).out pB.1 pB.2 rough'
          A sp Q hQ r hr s xs len mark (childPrimes N e θ) (childBadNat bad Q r xs)
          (intrinsic k p Q r s xs)
        have eq : chargeConstant*debt p.val s=
            (chargeConstant*MainReciprocalChildDebit.coeff N e θ p.val)*
            (∑q∈childPrimes N e θ,∑t∈range q,if childBadNat bad Q r xs q t then
              (FieldIncidences.X F S (2^next N e θ) p.val s.val q t:ℝ) else 0) := by
          exact (mul_assoc chargeConstant (MainReciprocalChildDebit.coeff N e θ p.val) _).symm
        rw [eq]
        simp only [fails,own,parentMean,chargeConstant,MainReciprocalChildDebit.coeff,F,S,θ,f]
        letI : NeZero p.val := parentNonzero p
        by_cases hown : intrinsic k p Q r s xs ∨ MainMarkedGridException.bad N e p.val Q r s ∨
          parentMean (e:=e) θ A Q r s/2 < |MainOriginalFibreMoment.hits (e:=e) N θ A .ordinary Q r s
            (PhysicalFiniteSampler.decode (n+2) xs)-parentMean (e:=e) θ A Q r s| <;>
          by_cases hclean : ((DescendantRecurrence.clean F S (2^next N e θ) p.val s.val (childPrimes N e θ)
            (childBadNat bad Q r xs)).card:ℝ)<parentMean (e:=e) θ A Q r s/4
        all_goals
          simp only [F,S,f,θ,parentMean] at hown hclean
          simpa only [F,S,f,θ,chargeConstant,MainReciprocalChildDebit.coeff,hown,hclean,
            true_or,false_or,or_true,or_false,if_true,if_false] using d
      · simp only [if_neg mark,mul_zero,add_zero,le_refl]
    have total := sum_le_sum (s:=J) (fun k hk=>
      sum_le_sum (s:=(univ : Finset (ParentPrime k))) (fun p _ =>
        sum_le_sum (s:=parentResidues p) (fun s _ =>atParent k hk p s)))
    simp_rw [sum_add_distrib,←mul_sum] at total
    have Qq (q : ChildPrime N e θ) : Q.Coprime q.val := by
      have data := childData q
      have qE := data.2.2.trans (Nat.pow_le_pow_right (by decide : 0<2) cut)
      have small := (guards e q.val ehi qE).2.2.1
      exact (primeCoprime data.1 (fieldPrimeData hQ).1 (small.trans_lt (fieldPrimeData hQ).2.1)).symm
    have Nq (q : ChildPrime N e θ) : ¬q.val∣N :=
      rough q.val (childData q).1 ((childData q).2.2.trans
        (Nat.pow_le_pow_right (by decide : 0<2) (cut.trans (ehi.trans top))))
    have anchor : FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ) := by
      rw [show f Q r=(A Q hQ r hr).form from fieldForm_at A hQ hr]
      exact (A Q hQ r hr).evaluation
    have shifted := exchange θ A J bad Q r xs len Qq Nq anchor
    exact total.trans (add_le_add_right (mul_le_mul_of_nonneg_left shifted c0) _)
  let mean := fun g : ℕ→ℕ→List (Option ℤ)→ℝ =>
    originalMean (M N) (fun Q r => SamplerTransfer.vector u.mean (n+2) (g Q r))
  have integrated : mean L≤mean (fun Q r xs => O Q r xs+chargeConstant*I Q r xs) := by
    apply originalMono
    intro Q hQ r hr
    exact vectorMonoLength u (n+2) _ _ (point Q hQ r hr)
  have add : mean (fun Q r xs => O Q r xs+chargeConstant*I Q r xs)=mean O+chargeConstant*mean I := by
    dsimp only [mean]
    simp_rw [vectorAdd,vectorScale]
    have m := originalScale (M N) chargeConstant (fun Q r=>SamplerTransfer.vector u.mean (n+2) (I Q r))
    unfold originalMean at m ⊢
    simp only [sum_add_distrib,add_div,m]
  rw [add] at integrated
  have left : mean L=failed := by
    dsimp only [mean,L,failed]
    simp_rw [markedMean,parentResidues,vectorSum,originalSum]
  have directEq : mean O=direct := by
    dsimp only [mean,O,direct]
    simp_rw [markedMean,parentResidues,vectorSum,originalSum]
  have loss : mean I≤(D N)^(17135:ℝ)*E+(D N)^(137:ℝ)*(D N)^(-(7/2:ℝ)*B N) := by
    have paid := (children n e deg elo ehi rough' J subJ A large sp bad
      (fun _ _ _ _ _ _ _ => True)).2
    dsimp only [mean,I,childResidues]
    simp_rw [vectorSum (univ : Finset (ChildPrime N e θ))]
    rw [originalSum]
    exact paid
  rw [left,directEq] at integrated
  exact integrated.trans (add_le_add_right (mul_le_mul_of_nonneg_left loss c0) _)

end MainParentChildExchange

#print axioms MainParentChildExchange.completeChildMark
#print axioms MainParentChildExchange.exchange
#print axioms MainParentChildExchange.original
