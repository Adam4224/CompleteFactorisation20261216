module

public import AuxiliaryRowRecurrence

@[expose] public section

/-! Astra 6.2. Field supply for every fixed pivot on all twenty printed
auxiliary rows, retaining the original field tape throughout. -/
noncomputable section
namespace AuxiliaryPrintedFieldSupply
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open AuxiliaryCleanTape AuxiliaryRowRecurrence AuxiliaryChildDebit
open scoped Topology Classical BigOperators
set_option maxHeartbeats 8200000
set_option maxRecDepth 25000

def first : Row := table.headD ⟨0,0,0,false⟩
def rest := table.tail

def follows (r s : Row) : Prop :=
  r.child=s.parent ∧ r.child≠OneNorm.Auxiliary.base ∧ s.source=false

instance (r s : Row) : Decidable (follows r s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def coherent : List Row→Prop
  | r::s::t => follows r s ∧ coherent (s::t)
  | _ => True

instance (l : List Row) : Decidable (coherent l) := by
  induction l with
  | nil => exact isTrue True.intro
  | cons r t ih =>
    cases t with
    | nil => exact isTrue True.intro
    | cons r' t =>
      change Decidable (follows r r' ∧ coherent (r'::t))
      exact @instDecidableAnd _ _ (inferInstanceAs (Decidable (follows r r'))) ih

theorem profile : first∈table ∧ first.source=true ∧
    first.parent=1024*OneNorm.Auxiliary.scale ∧ rest.length=19 ∧
    coherent (first::rest) ∧ ∀r∈rest,r∈table ∧ r.source=false := by
  have second : rest.all (fun r=>decide (r∈table ∧ r.source=false))=true := by decide
  exact ⟨by decide,by decide,by decide,by decide,by decide,
    fun r hr=>of_decide_eq_true (List.all_eq_true.mp second r hr)⟩

theorem capMatch {r s : Row} (h : follows r s) (N : ℕ) :
    childCap r N=parentCap s N := by
  obtain ⟨same,ne,flag⟩ := h
  have dd : s.parent≠OneNorm.Auxiliary.base := fun z=>ne (same.trans z)
  simp only [childCap,parentCap,childD,parentD,same,if_neg dd,flag,Bool.false_eq_true,if_false]

theorem firstCap (N : ℕ) : parentCap first N=alphabet mainD 1024 N := by
  have e := profile.2.2.1
  have eq : value first.parent=1024 := by
    rw [e]
    norm_num [value,units,OneNorm.Auxiliary.scale]
  simp only [parentCap,parentD,profile.2.1,if_true,eq]

theorem childBelowBR {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,childCap R N≤alphabet mainD 1024 N :=
  AuxiliaryTwentyReferences.compare (posDegree R).1 (realRow row).2.1 constants.2.2.1 (by norm_num)
    ((realRow row).2.2.2.2.1.trans_le (realRow row).2.2.2.1)

def status {n : ℕ} (N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) : List Row→State
  | [] => fun _ _ _ _ _=>False
  | r::t => withRow r N f (status N f t)

def mass {n : ℕ} (N : ℕ) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) : List Row→ℝ
  | [] => 0
  | r::t => total (M:=height d N) N (parentCap r N) u f (status N f (r::t))

def majorant (δ K : ℝ) : ℕ→ℝ
  | 0 => 0
  | k+1 => K*(δ+sqrt (majorant δ K k))

theorem massNext {n N : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    {r : Row} {l : List Row} (h : coherent (r::l)) :
    total (M:=height d N) N (childCap r N) u f (status N f l)=mass N u f l := by
  cases l with
  | nil =>
    simp only [mass,status,total]
    apply sum_eq_zero
    intro q hq
    have q0 : q.Prime := (mem_filter.mp hq).2
    letI : Fact q.Prime := ⟨q0⟩
    rw [termEq]
    have b : childMass (M:=height d N) u f (fun _ _ (_ : ZMod q) _=>False)=0 := by
      unfold childMass
      simp only [if_false,zeroOnMarks]
    rw [b,zero_div]
  | cons s t =>
    have e : follows r s := h.1
    rw [capMatch e N]
    rfl

theorem byLength {n N : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (K0 : 0≤AuxiliaryRowRecurrence.coefficient N)
    (step : ∀r∈table,r.source=false → ∀a : State,
      total (M:=height d N) N (parentCap r N) u f (withRow r N f a)≤
        AuxiliaryRowRecurrence.coefficient N*(AuxiliaryRowRecurrence.δ N+
          sqrt (total (M:=height d N) N (childCap r N) u f a))) :
    ∀l : List Row,(∀r∈l,r∈table ∧ r.source=false) → coherent l →
      mass N u f l≤majorant (AuxiliaryRowRecurrence.δ N) (AuxiliaryRowRecurrence.coefficient N) l.length := by
  intro l
  induction l with
  | nil => intro _ _;exact le_rfl
  | cons r t ih =>
    intro hy link
    have tail (a : Row) (ha : a∈t) := hy a (List.mem_cons_of_mem _ ha)
    have linkTail : coherent t := by cases t with
      | nil => trivial
      | cons e v => exact link.2
    have bound := ih tail linkTail
    have ri := hy r (List.mem_cons_self)
    have one := step r ri.1 ri.2 (status N f t)
    rw [massNext u f link] at one
    change mass N u f (r::t)≤_ at one
    exact one.trans (mul_le_mul_of_nonneg_left (add_le_add_right (sqrt_le_sqrt bound) _) K0)

theorem price : ∀ᶠ N : ℕ in atTop,
    0<AuxiliaryRowRecurrence.δ N ∧ AuxiliaryRowRecurrence.δ N≤1 ∧
    1≤AuxiliaryRowRecurrence.coefficient N ∧
    4*(AuxiliaryRowRecurrence.coefficient N)^2*(AuxiliaryRowRecurrence.δ N)^(1/(2:ℝ)^19)≤(D N)^(-1:ℝ) := by
  filter_upwards [geometry,Dtop.eventually_ge_atTop 4,
    OriginalWeightedExcess.reserveTop.eventually_ge_atTop ((282:ℝ)*(2:ℝ)^19/6)] with N geo d4 wide
  have dp := zero_lt_one.trans_le geo.1
  have B0 : 0≤B N := (by positivity : (0:ℝ)≤282*2^19/6).trans wide
  refine ⟨rpow_pos_of_pos dp _,rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [B0]),
    one_le_pow₀ (n := _) geo.1,?_⟩
  have g : -6*B N*(1/(2:ℝ)^19)≤-(282:ℝ) := by
    have x := (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mp wide
    rw [mul_one_div]
    apply (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) 19)).mpr
    linarith only [x]
  have unity : 4*(D N)^(-2:ℝ)≤(D N)^(-1:ℝ) := by
    have y := mul_le_mul_of_nonneg_right d4 (rpow_nonneg dp.le (-2:ℝ))
    conv at y => rhs; lhs; rw [←rpow_one (D N)]
    rw [←rpow_add dp] at y
    simpa only [show (1:ℝ)+(-2)=-1 by norm_num] using y
  have p := rpow_le_rpow_of_exponent_le geo.1 g
  change 4*((D N)^140)^2*((D N)^(-6*B N))^(1/(2:ℝ)^19)≤_
  rw [←rpow_mul dp.le]
  calc
    _ ≤ 4*((D N)^140)^2*(D N)^(-(282:ℝ)) := mul_le_mul_of_nonneg_left p (by positivity)
    _ = 4*(D N)^(-2:ℝ) := by
      rw [←pow_mul,show 140*2=280 by decide,←rpow_natCast]
      rw [mul_assoc,←rpow_add dp]
      norm_num
    _ ≤ _ := unity

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n p : ℕ),n+2=degree d N → p.Prime → p≤alphabet mainD 1024 N →
    (∀l : ℕ,l.Prime → l≤alphabet mainD 1024 N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (large : 64≤N.size),
    let u := AuxiliaryActualRootLaw.sampler N large
    let M := height d N
    let f := base.form
    let bad : Status first N := fun q=>status N f rest q.val
    tapeMean u M (n+2) (fun Q r xs=>if AuxiliaryCleanSource.failed first N p f bad Q r xs then 1 else 0)≤
      (D N)^(-1:ℝ) := by

  have allRows : ∀ᶠ N : ℕ in atTop,∀R∈table, R.source=false →
      ∀n : ℕ,n+2=degree d N →
      (∀l : ℕ,l.Prime → l≤alphabet mainD AuxiliaryPrintedProfile.a N → ¬l∣N) →
      (∀q : Child R N,¬q.val∣N) →
      ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
      ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (large : 64≤N.size) (a : State),
      let u := AuxiliaryActualRootLaw.sampler N large
      let M := height d N
      let f := base.form
      let E := total (M:=M) N (childCap R N) u f a
      total (M:=M) N (parentCap R N) u f (withRow R N f a)≤coefficient N*(δ N+sqrt E) := by
    apply AuxiliaryObservedTape.allRows
    intro R row
    by_cases internal : R.source=false
    · exact (AuxiliaryRowRecurrence.step rh grh row internal).mono (fun _ h _=>h)
    · exact Filter.Eventually.of_forall (fun _ h=>(internal h).elim)

  have cut := AuxiliaryObservedTape.allRows (fun R h=>childBelowBR h)
  have BA := AuxiliaryTwentyReferences.compare constants.2.2.1 constants.2.1 constants.2.2.1 (by norm_num : (0:ℝ)<1024)
    (by norm_num [AuxiliaryPrintedProfile.a,baseLevel,units,OneNorm.Auxiliary.base,OneNorm.Auxiliary.scale])
  filter_upwards [allRows,cut,BA,price,AuxiliaryRowRecurrence.source rh grh profile.1 profile.2.1]
    with N all cut BA prices source
  intro n p deg pr pCap rough B₂ mon irr bd base large u M f bad
  have low (l : ℕ) (lp : l.Prime) (hi : l≤alphabet mainD AuxiliaryPrintedProfile.a N) : ¬l∣N :=
    rough l lp (hi.trans BA)
  have noDiv (R : Row) (Rtab : R∈table) (q : Child R N) : ¬q.val∣N :=
    rough q.val (Fact.out : q.val.Prime) ((childBounds q).2.trans (cut R Rtab))
  have pN : N.Coprime p := (pr.coprime_iff_not_dvd.mpr (rough p pr pCap)).symm
  have K0 := zero_le_one.trans prices.2.2.1
  have chain := profile.2.2.2.2.1
  have tailChain : coherent rest := by
    cases R : rest with
    | nil => trivial
    | cons r t =>
      rw [R] at chain
      exact chain.2
  have tail := byLength u f K0 (fun R h internal a=>
    all R h internal n deg low (noDiv R h) B₂ mon irr bd base large a) rest profile.2.2.2.2.2 tailChain
  have src := source n p deg pr.pos pN ((firstCap N).symm ▸ pCap)
    low (noDiv first profile.1) B₂ mon irr bd base large (status N f rest)
  change _≤AuxiliaryRowRecurrence.coefficient N*(AuxiliaryRowRecurrence.δ N+
    sqrt (total (M:=M) N (childCap first N) u f (status N f rest))) at src
  rw [massNext u f chain] at src
  have q := src.trans (mul_le_mul_of_nonneg_left (add_le_add_right (sqrt_le_sqrt tail) _) K0)
  change _≤majorant (AuxiliaryRowRecurrence.δ N) (AuxiliaryRowRecurrence.coefficient N) (rest.length+1) at q
  have b := AuxiliaryScheduleBounds.iteration prices.1 prices.2.1 prices.2.2.1
    (majorant (AuxiliaryRowRecurrence.δ N) (AuxiliaryRowRecurrence.coefficient N)) rfl (fun _=>le_rfl) rest.length
  rw [profile.2.2.2.1] at b
  exact q.trans (b.trans prices.2.2.2)

end AuxiliaryPrintedFieldSupply
#print axioms AuxiliaryPrintedFieldSupply.original
