module

public import OriginalSmoothRationalGrid
public import FiniteGaussianRoot
public import ActualFieldDegree

@[expose] public section

/-! Astra 6.2. The fifth source window, a fixed incoming prime, and the
actual empty child slopes whose incidences are charged on the same field. -/
noncomputable section
namespace FifthWindowCase
open Finset Real
open scoped Classical BigOperators

def traps (q L : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  ((range (L+1)) ×ˢ (Icc 1 L)).image (fun z => (z.1:ZMod q)/(z.2:ZMod q))

theorem trapCount (q L : ℕ) [Fact q.Prime] : (traps q L).card≤(L+1)*L := by
  exact card_image_le.trans_eq (by simp [card_product])

theorem emptyChild {q L a b : ℕ} [Fact q.Prime] (s : ZMod q)
    (short : s∈traps q L) (den : L<b) (sizeA : a*L<q) (sizeB : b*L<q)
    (primitive : a.Coprime b) (positive : 0<b) : (a:ZMod q)≠s*(b:ZMod q) := by
  obtain ⟨⟨h,k⟩,hk,eq⟩ := mem_image.mp short
  obtain ⟨hl,kl⟩ := mem_product.mp hk
  have hL : h≤L := Nat.le_of_lt_succ (mem_range.mp hl)
  obtain ⟨k1,kL⟩ := mem_Icc.mp kl
  have kq : k<q := (kL.trans (Nat.le_mul_of_pos_left L positive)).trans_lt sizeB
  have kn : (k:ZMod q)≠0 := fun z => (not_le.mpr kq)
    (Nat.le_of_dvd k1 ((ZMod.natCast_eq_zero_iff _ _).mp z))
  intro hit
  have mod : ((a*k:ℕ):ZMod q)=((b*h:ℕ):ZMod q) := by
    push_cast
    rw [hit,←eq]
    dsimp only
    field_simp
  have same := (ZMod.natCast_eq_natCast_iff _ _ _).mp mod
  change (a*k)%q=(b*h)%q at same
  rw [Nat.mod_eq_of_lt ((Nat.mul_le_mul_left a kL).trans_lt sizeA),
    Nat.mod_eq_of_lt ((Nat.mul_le_mul_left b hL).trans_lt sizeB)] at same
  have div : b∣a*k := ⟨h,same⟩
  exact (not_le.mpr (kL.trans_lt den)) (Nat.le_of_dvd k1 (primitive.symm.dvd_of_dvd_mul_left div))

def parentCount (q V : ℕ) [NeZero q] (s : ZMod q) : ℕ :=
  ∑b∈range V, ((range V).filter (fun a : ℕ => (a:ZMod q)=s*b)).card

theorem parentBound {q V : ℕ} [NeZero q] (s : ZMod q) :
    (parentCount q V s:ℝ)≤(V:ℝ)*(1+(V:ℝ)/q) := by
  have per (b : ℕ) : (((range V).filter (fun a : ℕ => (a:ZMod q)=s*b)).card:ℝ)≤1+(V:ℝ)/q := by
    let t := (s*(b:ZMod q)).val
    have sets : (range V).filter (fun a : ℕ => (a:ZMod q)=s*b)=ProgressionSieve.progression 0 V q t := by
      ext a
      simp only [ProgressionSieve.progression,mem_filter,mem_range,mem_Ico,zero_add,zero_le,true_and]
      apply and_congr_right
      intro _
      rw [←ZMod.natCast_eq_natCast_iff]
      simp [t]
    rw [sets]
    have bd := (abs_le.mp (ProgressionSieve.phaseError 0 V q t (NeZero.pos q))).2
    linarith
  simp only [parentCount,Nat.cast_sum]
  exact (sum_le_sum (fun b (_ : b∈range V) => per b)).trans_eq (by simp;ring)


def hit {q : ℕ} (t : ZMod q) : Option ℤ→ℝ
  | none => 0
  | some a => if (a:ZMod q)=t then 1 else 0

theorem isTest {q : ℕ} (t : ZMod q) : SamplerTransfer.Test (hit t) := by
  intro z
  cases z with
  | none => norm_num [hit]
  | some a => by_cases h : (a:ZMod q)=t <;> simp [hit,h]

theorem idealHit {q : ℕ} (t : ZMod q) (σ : ℝ) :
    SamplerTransfer.ideal σ (hit t)=RootLikelihood.probability σ t := by
  unfold SamplerTransfer.ideal SamplerTransfer.idealRaw RootLikelihood.probability RootLikelihood.part
  congr 1
  let A : Set ℤ := {z | (z:ZMod q)=t}
  let g := fun z : ℤ => GaussianFibres.gaussian σ (z:ℝ)
  calc
    _ = ∑' i : ℤ,A.indicator g i := by
      apply tsum_congr
      intro i
      by_cases h : (i:ZMod q)=t <;> simp [hit,Set.indicator,A,g,h]
    _ = _ := (_root_.tsum_subtype A g).symm

theorem idealCap {q : ℕ} [NeZero q] {σ : ℝ} (big : (q:ℝ)≤σ) (t : ZMod q) :
    (q:ℝ)*SamplerTransfer.ideal σ (hit t)≤5 := by
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have sp : 0<σ := qp.trans_le big
  have unit : GaussianFibres.thetaError 1≤2/3 := by
    have b : exp (-Real.pi)≤1/4 := by
      rw [Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp Real.pi,Real.pi_gt_three])
    unfold GaussianFibres.thetaError
    simp only [one_pow,mul_one]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by linarith only [b])).mpr
    linarith only [b]
  have e := (GaussianFibres.thetaErrorAntitone (by norm_num : (0:ℝ)<1) ((one_le_div qp).mpr big)).trans unit
  have ep : GaussianFibres.thetaError (σ/q)<1 := by linarith only [e]
  have cap := (RootLikelihood.residueProbability (NeZero.pos q) t sp ep).2
  rw [idealHit]
  exact cap.trans ((div_le_iff₀ (sub_pos.mpr ep)).mpr (by linarith only [e]))

theorem boundedCap {q : ℕ} [NeZero q] (t : ZMod q) (j σ : ℕ) (large : 64≤j)
    (wide : q≤σ) (small : (q:ℝ)≤exp ((j:ℝ)^2)) (w : ℤ→ℝ) (M : ℝ)
    (capacity : (FiniteGaussianCost.points σ j).card≤M)
    (volume : M≤6*(FiniteGaussianCost.radius σ j:ℝ))
    (positive : ∀a∈FiniteGaussianCost.points σ j,0≤w a)
    (rounded : ∀a∈FiniteGaussianCost.points σ j,0≤GaussianFibres.gaussian σ a-w a ∧
      GaussianFibres.gaussian σ a-w a≤FiniteGaussianCost.precision j) :
    (q:ℝ)*SamplerTransfer.draw (FiniteGaussianCost.points σ j) w M (j^24) (hit t)≤6 := by
  let f := fun xs : List (Option ℤ) => hit t xs.head?.join
  have both := FiniteGaussianCost.product j σ 1 large ((NeZero.pos q).trans_le wide) (by omega)
    w M capacity volume positive rounded f (fun xs => isTest t xs.head?.join)
  change |SamplerTransfer.draw _ w M (j^24) (hit t)-SamplerTransfer.ideal σ (hit t)|≤_ at both
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have charge := FiniteGaussianRoot.price (by exact_mod_cast large : (64:ℝ)≤j) qp small
  have last := exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j) 9))
  have paid := mul_le_mul_of_nonneg_left (abs_le.mp both).2 qp.le
  have ideal := idealCap (q:=q) (by exact_mod_cast wide : (q:ℝ)≤σ) t
  nlinarith only [paid,ideal,charge,last,mul_nonneg qp.le (exp_pos (-((j:ℝ)^10))).le]


/-- The public filter may read the sampled coefficient and all earlier data. -/
def selectedCount (q V : ℕ) [NeZero q] (s : ZMod q)
    (keep : Option ℤ → ZMod q → ℕ → ℕ → Prop) (z : Option ℤ) : ℕ :=
  ∑ b ∈ range V, ((range V).filter (fun a : ℕ => (a:ZMod q)=s*b ∧ keep z s a b)).card

theorem selectedLe {q V : ℕ} [NeZero q] (s : ZMod q)
    (keep : Option ℤ → ZMod q → ℕ → ℕ → Prop) (z : Option ℤ) :
    selectedCount q V s keep z ≤ parentCount q V s := by
  apply sum_le_sum
  intro b _
  exact card_le_card (fun a h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)

def rootTest {q : ℕ} (base step rest : ZMod q) : Option ℤ → ℝ
  | none => 0
  | some z => if base+step*(rest+(z:ZMod q))=0 then 1 else 0

theorem rootResidue {q : ℕ} [Fact q.Prime] (base step rest : ZMod q)
    (excluded : step=0 → base≠0) (z : Option ℤ) :
    rootTest base step rest z ≤ hit (-(base+step*rest)/step) z := by
  cases z with
  | none => rfl
  | some c =>
    by_cases h : base+step*(rest+(c:ZMod q))=0
    · have n : step≠0 := by
        intro v
        exact excluded v (by simpa [v] using h)
      have solved : (c:ZMod q)=-(base+step*rest)/step := (eq_div_iff n).mpr (by
        linear_combination h)
      simp only [rootTest,hit,if_pos h,if_pos solved,le_refl]
    · simp only [rootTest,h,if_false]
      exact (isTest _ _).1

/-- Scalar homogeneity also holds on the atom for exhaustion of all trials. -/
theorem drawMul (S : Finset ℤ) (w : ℤ→ℝ) (M t : ℝ) (k : ℕ) (f : Option ℤ→ℝ) :
    SamplerTransfer.draw S w M k (fun z => t*f z)=t*SamplerTransfer.draw S w M k f := by
  have distribute : (∑ z∈S,w z*(t*f (some z)))/M=t*((∑ z∈S,w z*f (some z))/M) := by
    rw [show (∑z∈S,w z*(t*f (some z)))=∑z∈S,t*(w z*f (some z)) from
      sum_congr rfl (fun _ _ => by ring),←mul_sum]
    ring
  unfold SamplerTransfer.draw
  rw [distribute]
  induction k with
  | zero => rfl
  | succ k ih => simp only [BoundedGaussian.trial,ih]; ring

/-- The base form evaluates to the input at its rational root after clearing
the unit denominator. This includes the slope where the perturbation vanishes. -/
theorem excludedSlope {q : ℕ} [Fact q.Prime] {Q r N : ZMod q} {d : ℕ}
    (F : Polynomial (ZMod q)) (uq : Q≠0) (oddq : (2:ZMod q)≠0) (un : N≠0)
    (anchor : Q^d*F.eval (r/Q)=N) (s : ZMod q) :
    2*(Q*s-r)=0 → F.eval s≠0 := by
  intro zero
  have atRoot : Q*s=r := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left oddq)
  have slope : s=r/Q := (eq_div_iff uq).mpr ((mul_comm s Q).trans atRoot)
  intro bad
  rw [←slope,bad,mul_zero] at anchor
  exact un anchor.symm

/-- The weight of actual accepted parent incidences at a root of the sampled
field. The remaining polynomial can encode any realized higher coordinates. -/
def incidence {q : ℕ} [Fact q.Prime] (V : ℕ) (F C : Polynomial (ZMod q))
    (Q r s : ZMod q) (keep : Option ℤ → ZMod q → ℕ → ℕ → Prop) (z : Option ℤ) : ℝ :=
  selectedCount q V s keep z * rootTest (F.eval s) (2*(Q*s-r)) (C.eval s) z

open FiniteGaussianCost in
theorem oneSlope {q : ℕ} [Fact q.Prime] (V : ℕ) (F C : Polynomial (ZMod q))
    {Q r N : ZMod q} {d : ℕ} (uq : Q≠0) (oddq : (2:ZMod q)≠0) (un : N≠0)
    (anchor : Q^d*F.eval (r/Q)=N) (s : ZMod q)
    (keep : Option ℤ → ZMod q → ℕ → ℕ → Prop) (j σ : ℕ) (large : 64≤j)
    (wide : q≤σ) (small : (q:ℝ)≤exp ((j:ℝ)^2)) (w : ℤ→ℝ) (M : ℝ)
    (capacity : (points σ j).card≤M) (volume : M≤6*(radius σ j:ℝ))
    (positive : ∀a∈points σ j,0≤w a)
    (rounded : ∀a∈points σ j,0≤GaussianFibres.gaussian σ a-w a ∧
      GaussianFibres.gaussian σ a-w a≤precision j) :
    (q:ℝ)*SamplerTransfer.draw (points σ j) w M (j^24) (incidence V F C Q r s keep) ≤
      6*((V:ℝ)*(1+(V:ℝ)/q)) := by
  let t : ZMod q := -(F.eval s+2*(Q*s-r)*C.eval s)/(2*(Q*s-r))
  let P := SamplerTransfer.draw (points σ j) w M (j^24)
  have dom (z) : incidence V F C Q r s keep z ≤ (parentCount q V s:ℝ)*hit t z := by
    apply mul_le_mul (Nat.cast_le.mpr (selectedLe s keep z))
      (rootResidue _ _ _ (excludedSlope F uq oddq un anchor s) z) _ (Nat.cast_nonneg _)
    cases z with
    | none => norm_num [rootTest]
    | some v => dsimp [rootTest]; split <;> norm_num
  have max1 (a : ℤ) : GaussianFibres.gaussian σ a≤1 := exp_le_one_iff.mpr (by
    nlinarith only [mul_nonneg Real.pi_pos.le (sq_nonneg ((a:ℝ)/σ))])
  have cap : (∑a∈points σ j,w a)≤M := ((sum_le_sum (s:=points σ j)
    (fun a ha => (sub_nonneg.mp (rounded a ha).1).trans (max1 a))).trans_eq (by simp)).trans capacity
  have el : (0:ℤ)∈points σ j := by simp [points]
  have mp := (Nat.cast_pos.mpr (card_pos.mpr ⟨_,el⟩) : (0:ℝ)<(points σ j).card).trans_le capacity
  have order := FiniteGaussianRoot.ordered _ w M (j^24) mp positive cap _ _ dom
  rw [drawMul] at order
  have up := boundedCap t j σ large wide small w M capacity volume positive rounded
  calc
    _ ≤ (q:ℝ)*((parentCount q V s:ℝ)*P (hit t)) :=
      mul_le_mul_of_nonneg_left order (Nat.cast_nonneg q)
    _ = (parentCount q V s:ℝ)*((q:ℝ)*P (hit t)) := by ring
    _ ≤ (parentCount q V s:ℝ)*6 := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _)
    _ ≤ 6*((V:ℝ)*(1+(V:ℝ)/q)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (parentBound s) (by norm_num)

theorem drawAdd (S : Finset ℤ) (w : ℤ→ℝ) (M : ℝ) (k : ℕ) (f g : Option ℤ→ℝ) :
    SamplerTransfer.draw S w M k (fun z => f z+g z)=
      SamplerTransfer.draw S w M k f+SamplerTransfer.draw S w M k g := by
  unfold SamplerTransfer.draw
  simp only [mul_add,sum_add_distrib,add_div]
  induction k with
  | zero => rfl
  | succ k ih => simp only [BoundedGaussian.trial,ih]; ring

theorem drawSum {ι : Type*} (S : Finset ℤ) (w : ℤ→ℝ) (M : ℝ) (k : ℕ)
    (T : Finset ι) (f : ι→Option ℤ→ℝ) :
    SamplerTransfer.draw S w M k (fun z => ∑ i∈T,f i z) =
      ∑ i∈T,SamplerTransfer.draw S w M k (f i) := by
  induction T using Finset.induction_on with
  | empty => simpa using drawMul S w M 0 k (fun _ => 0)
  | @insert i T hi ih =>
    simp only [sum_insert hi]
    rw [drawAdd,ih]

open FiniteGaussianCost in
structure Sampler where
  j : ℕ
  σ : ℕ
  w : ℤ→ℝ
  M : ℝ
  large : 64≤j
  capacity : (points σ j).card≤M
  volume : M≤6*(radius σ j:ℝ)
  positive : ∀a∈points σ j,0≤w a
  rounded : ∀a∈points σ j,0≤GaussianFibres.gaussian σ a-w a ∧
    GaussianFibres.gaussian σ a-w a≤precision j

def Sampler.mean (u : Sampler) := SamplerTransfer.draw (FiniteGaussianCost.points u.σ u.j) u.w u.M (u.j^24)

def trappedIncidence {q : ℕ} [Fact q.Prime] (V child : ℕ) (F C : Polynomial (ZMod q))
    (Q r : ZMod q) (keep : Option ℤ → ZMod q → ℕ → ℕ → Prop) (z : Option ℤ) : ℝ :=
  ∑s∈traps q (q/(8*child)),incidence V F C Q r s keep z

/-- A true same-field sum, with the identical Gaussian coordinate and
post-sampling selection at every slope. No independence between slopes. -/
theorem onePrime (u : Sampler) {q V child : ℕ} [Fact q.Prime] (_cp : 0<child) (qv : q≤V)
    (wide : q≤u.σ) (small : (q:ℝ)≤exp ((u.j:ℝ)^2)) (F C : Polynomial (ZMod q))
    {Q r N : ZMod q} {d : ℕ} (uq : Q≠0) (oddq : (2:ZMod q)≠0) (un : N≠0)
    (anchor : Q^d*F.eval (r/Q)=N) (keep : Option ℤ → ZMod q → ℕ → ℕ → Prop) :
    u.mean (trappedIncidence V child F C Q r keep) ≤ (3/8:ℝ)*((V:ℝ)/child)^2 := by
  let L := q/(8*child)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let v := (V:ℝ)/q
  have one : 1≤v := (one_le_div qp).mpr (Nat.cast_le.mpr qv)
  have single (s : ZMod q) : u.mean (incidence V F C Q r s keep) ≤ 12*v^2 := by
    have raw := oneSlope V F C uq oddq un anchor s keep u.j u.σ u.large wide small
      u.w u.M u.capacity u.volume u.positive u.rounded
    calc
      _ ≤ (6*((V:ℝ)*(1+v)))/q := (le_div_iff₀ qp).mpr (by simpa only [mul_comm _ (q:ℝ),Sampler.mean,v] using raw)
      _ = 6*v*(1+v) := by dsimp only [v]; ring
      _ ≤ 12*v^2 := by nlinarith only [one,mul_nonneg (sub_nonneg.mpr one) (zero_le_one.trans one)]
  have count : ((traps q L).card:ℝ) ≤ 2*(L:ℝ)^2 := by
    have c := trapCount q L
    have nat : (L+1)*L≤2*L^2 := by
      cases L with
      | zero => norm_num
      | succ m => nlinarith only [Nat.zero_le m,Nat.zero_le (m^2)]
    exact_mod_cast c.trans nat
  have short : (8:ℝ)*child*L≤q := by
    exact_mod_cast (show 8*child*L≤q from (Nat.mul_comm _ _).trans_le (Nat.div_mul_le_self _ _))
  have narrow : (L:ℝ)*v ≤ (V:ℝ)/(8*child) := by
    calc
      _ = (8*(child:ℝ)*L/q)*((V:ℝ)/(8*child)) := by dsimp only [v]; field_simp <;> ring
      _ ≤ 1*((V:ℝ)/(8*child)) := mul_le_mul_of_nonneg_right ((div_le_one qp).mpr short) (by positivity)
      _ = _ := one_mul _
  change u.mean (fun z => ∑s∈traps q L,incidence V F C Q r s keep z) ≤ _
  rw [Sampler.mean,drawSum]
  calc
    _ ≤ ∑s∈traps q L,12*v^2 := sum_le_sum (fun s _ => single s)
    _ = (traps q L).card*(12*v^2) := by simp
    _ ≤ 2*(L:ℝ)^2*(12*v^2) := mul_le_mul_of_nonneg_right count (by positivity)
    _ = 24*((L:ℝ)*v)^2 := by ring
    _ ≤ 24*((V:ℝ)/(8*child))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg L) (zero_le_one.trans one)) narrow 2) (by norm_num)
    _ = _ := by ring

def primeOctave (Y : ℕ) := (Ioc (Y/2) Y).filter Nat.Prime

abbrev InOctave (Y : ℕ) := {q : ℕ // q∈primeOctave Y}

instance {Y : ℕ} (q : InOctave Y) : Fact q.val.Prime := ⟨(mem_filter.mp q.property).2⟩

def baseForm {d : ℕ} (q : ℕ) (f : Fin (d+1)→ℤ) : Polynomial (ZMod q) :=
  ∑i : Fin (d+1),Polynomial.C (f i:ZMod q)*Polynomial.X^(i:ℕ)

theorem baseAnchor {d q : ℕ} [Fact q.Prime] (f : Fin (d+1)→ℤ) (r Q N : ℕ)
    (uq : (Q:ZMod q)≠0) (identity : ∑i : Fin (d+1),f i*(r:ℤ)^(i:ℕ)*(Q:ℤ)^(d-i.val)=N) :
    (Q:ZMod q)^d*(baseForm q f).eval ((r:ZMod q)/Q)=(N:ZMod q) := by
  have lifted := congrArg (fun z : ℤ => (z : ZMod q)) identity
  push_cast at lifted
  rw [baseForm,Polynomial.eval_finsetSum,mul_sum]
  refine (sum_congr rfl (fun i _ => ?_)).trans lifted
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,div_pow]
  have iL : i.val≤d := Nat.le_of_lt_succ i.isLt
  have split : (Q:ZMod q)^d=(Q:ZMod q)^i.val*(Q:ZMod q)^(d-i.val) := by
    rw [←pow_add,show i.val+(d-i.val)=d by omega]
  rw [split]; field_simp <;> ring

theorem primeUnit {q p : ℕ} [Fact q.Prime] (pp : p.Prime) (short : q<p) : (p:ZMod q)≠0 := by
  intro zero
  rcases (Nat.dvd_prime pp).mp ((ZMod.natCast_eq_zero_iff _ _).mp zero) with h|h
  · exact (Fact.out : q.Prime).ne_one h
  · omega

/-- Higher coefficients are arbitrary at this stage of the fibre integral.
The public filter can depend on all coefficients, the prime, its root and point. -/
def octaveIncidence {d : ℕ} (Y V child Q r : ℕ) (f : Fin (d+1)→ℤ) (C : Polynomial ℤ)
    (keep : (q : InOctave Y) → Option ℤ → ZMod q.val → ℕ → ℕ → Prop) (z : Option ℤ) : ℝ :=
  ∑q : InOctave Y,trappedIncidence V child (baseForm q.val f)
    (C.map (Int.castRingHom (ZMod q.val))) Q r (keep q) z

theorem octaveBound (u : Sampler) {d Y V child P P' Q r : ℕ} (cp : 0<child)
    (large : 4≤Y) (YV : Y≤V) (Yσ : Y≤u.σ) (small : (Y:ℝ)≤exp ((u.j:ℝ)^2))
    (p : P.Prime) (p' : P'.Prime) (fq : Q.Prime) (YP : Y<P) (YP' : Y<P') (YQ : Y<Q)
    (f : Fin (d+1)→ℤ) (identity : ∑ i : Fin (d+1),f i*(r:ℤ)^(i:ℕ)*(Q:ℤ)^(d-i.val)=(P*P':ℕ))
    (C : Polynomial ℤ) (keep : (q : InOctave Y) → Option ℤ → ZMod q.val → ℕ → ℕ → Prop) :
    u.mean (octaveIncidence Y V child Q r f C keep) ≤ (3/8:ℝ)*Y*((V:ℝ)/child)^2 := by
  have each (q : InOctave Y) :
      u.mean (trappedIncidence V child (baseForm q.val f) (C.map (Int.castRingHom (ZMod q.val)))
        Q r (keep q)) ≤ (3/8:ℝ)*((V:ℝ)/child)^2 := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp q.property).1
    have q2 : 2<q.val := by omega
    have oddq : (2:ZMod q.val)≠0 := fun h => (not_le.mpr q2)
      (Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q.val).mp h))
    have uq := primeUnit fq (hi.trans_lt YQ)
    have un : ((P*P':ℕ):ZMod q.val)≠0 := by
      rw [Nat.cast_mul]; exact mul_ne_zero (primeUnit p (hi.trans_lt YP)) (primeUnit p' (hi.trans_lt YP'))
    exact onePrime u cp (hi.trans YV) (hi.trans Yσ) ((Nat.cast_le.mpr hi).trans small) _ _
      uq oddq un (baseAnchor f r Q (P*P') uq identity) (keep q)
  have num : Fintype.card (InOctave Y) ≤ Y := by
    rw [Fintype.card_coe]
    exact (card_filter_le _ _).trans ((Nat.card_Ioc _ _).trans_le (Nat.sub_le _ _))
  unfold octaveIncidence Sampler.mean
  rw [drawSum]
  calc
    _ ≤ ∑_q : InOctave Y,(3/8:ℝ)*((V:ℝ)/child)^2 := sum_le_sum (fun q _ => each q)
    _ = (Fintype.card (InOctave Y):ℝ)*((3/8:ℝ)*((V:ℝ)/child)^2) := by simp
    _ ≤ (Y:ℝ)*((3/8:ℝ)*((V:ℝ)/child)^2) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr num) (by positivity)
    _ = _ := by ring

theorem impossibleInBox {Y child q a b : ℕ} [Fact q.Prime] (qY : q≤Y)
    (width : Y≤child^2) (cp : 0<child) (aV : a≤child) (bV : b≤child)
    (strip : child<2*b) (prim : a.Coprime b) (s : ZMod q)
    (trap : s∈traps q (q/(8*child))) : (a:ZMod q)≠s*(b:ZMod q) := by
  let L := q/(8*child)
  have raw : L*(8*child)≤q := Nat.div_mul_le_self _ _
  have small : (8*L)*child ≤ child*child := by
    rw [show (8*L)*child=L*(8*child) by ring,←sq]; exact raw.trans (qY.trans width)
  have den : 8*L≤child := le_of_mul_le_mul_right small cp
  have nonzero : 0<q := (Fact.out : q.Prime).pos
  have term : child*L<q := by
    by_cases zero : L=0
    · simpa [zero] using nonzero
    · have pos : 0<child*L := Nat.mul_pos cp (Nat.pos_of_ne_zero zero)
      nlinarith only [raw,pos]
  exact emptyChild s trap (by omega) ((Nat.mul_le_mul_right L aV).trans_lt term)
    ((Nat.mul_le_mul_right L bV).trans_lt term) prim (by omega)

theorem drawConst (S : Finset ℤ) (w : ℤ→ℝ) (M t : ℝ) (k : ℕ) :
    SamplerTransfer.draw S w M k (fun _ => t)=t := by
  unfold SamplerTransfer.draw
  rw [←sum_mul]
  induction k with
  | zero => rfl
  | succ k ih => simp only [BoundedGaussian.trial,ih]; ring

theorem Sampler.mono (u : Sampler) (f g : Option ℤ→ℝ) (h : ∀a,f a≤g a) :
    u.mean f≤u.mean g := by
  open FiniteGaussianCost in
    let S := points u.σ u.j
    have max1 (a : ℤ) : GaussianFibres.gaussian u.σ a≤1 := exp_le_one_iff.mpr (by
      nlinarith only [mul_nonneg Real.pi_pos.le (sq_nonneg ((a:ℝ)/u.σ))])
    have cap : (∑ a∈S,u.w a)≤u.M := ((sum_le_sum (s:=S) (fun a ha =>
      (sub_nonneg.mp (u.rounded a ha).1).trans (max1 a))).trans_eq (by simp [S])).trans u.capacity
    have a : (0:ℤ)∈S := by simp [S,points]
    have mp := (Nat.cast_pos.mpr (card_pos.mpr ⟨_,a⟩) : (0:ℝ)<S.card).trans_le u.capacity
    exact FiniteGaussianRoot.ordered _ _ _ _ mp u.positive cap f g h

theorem vectorConst (u : Sampler) (t : ℝ) (k : ℕ) :
    SamplerTransfer.vector u.mean k (fun _ => t)=t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change u.mean (fun _ => SamplerTransfer.vector u.mean k (fun _ => t))=t
    simp only [ih]
    exact drawConst _ _ _ _ _

def higher : List (Option ℤ) → Polynomial ℤ
  | [] => 0
  | z::xs => Polynomial.X*(Polynomial.C (z.getD 0)+higher xs)

/-- All failed coefficient draws have zero incidence. An arbitrary
public history can use the entire realized field to thin its occurrences. -/
def debit (u : Sampler) {d : ℕ} (Y V child Q r : ℕ) (f : Fin (d+1)→ℤ)
    (weight : ℝ) (keep : List (Option ℤ) → (q : InOctave Y) → Option ℤ →
      ZMod q.val → ℕ → ℕ → Prop) : ℝ :=
  SamplerTransfer.vector u.mean (d-1) (fun xs => u.mean (fun z =>
    weight*octaveIncidence Y V child Q r f (higher xs)
      (fun q c s a b => none∉xs ∧ keep xs q c s a b) z))

theorem originalLaw (u : Sampler) {d Y V child P P' Q r : ℕ} (cp : 0<child)
    (large : 4≤Y) (YV : Y≤V) (Yσ : Y≤u.σ) (small : (Y:ℝ)≤exp ((u.j:ℝ)^2))
    (p : P.Prime) (p' : P'.Prime) (fq : Q.Prime) (YP : Y<P) (YP' : Y<P') (YQ : Y<Q)
    (f : Fin (d+1)→ℤ) (identity : ∑ i : Fin (d+1),f i*(r:ℤ)^(i:ℕ)*(Q:ℤ)^(d-i.val)=(P*P':ℕ))
    (weight : ℝ) (nonneg : 0≤weight)
    (keep : List (Option ℤ) → (q : InOctave Y) → Option ℤ → ZMod q.val → ℕ → ℕ → Prop) :
    debit u Y V child Q r f weight keep ≤ weight*((3/8:ℝ)*Y*((V:ℝ)/child)^2) := by
  unfold debit
  apply (FiniteGaussianRoot.listOrdered u.mean u.mono (d-1) _ (fun _ => _) (fun xs => ?_)).trans_eq
    (vectorConst u _ _)
  rw [Sampler.mean,drawMul]
  exact mul_le_mul_of_nonneg_left (octaveBound u cp large YV Yσ small p p' fq YP YP' YQ f identity
    (higher xs) (fun q c s a b => none∉xs ∧ keep xs q c s a b)) nonneg

open Filter IntegerInputScales
open scoped Topology

/-- Integer cutoffs of the fixed schedule used in section 6. -/
def mainDegree (N : ℕ) := ActualFieldDegree.degree (83/100) N
def kTop (N : ℕ) := (359*mainDegree N+414)/415
def topBits (N : ℕ) := (N.size-5)/(2*kTop N)-1
def timeBits (N : ℕ) := mainDegree N*N.size.size
def baseBits (N : ℕ) := ⌈(9614997/10000000:ℝ)*timeBits N/(83/100)⌉₊
def boxBits (e base : ℕ) := (5001*e+5099*base+9999)/10000
def interior : ℝ := (1+(5001/10000)/(359/415))*(83/100:ℝ)⁻¹^3+1/1000000000
def thetaTop (N : ℕ) : ℝ :=
  if ⌈Real.sqrt (mainDegree N)⌉₊*timeBits N < topBits N then 61/50 else 69/20
def firstBits (N : ℕ) := max (baseBits N)
  ⌈((5001/10000:ℝ)*topBits N+(5099/10000:ℝ)*baseBits N+interior*timeBits N)/thetaTop N⌉₊

theorem widthMargin (e A : ℕ) : 5001*e ≤ 10000*boxBits e A := by
  unfold boxBits; omega

theorem widthPrice (e A : ℕ) :
    (((2^e:ℕ):ℝ)/((2^(boxBits e A):ℕ):ℝ)^2) ≤ exp (-(e:ℝ)*log 2/5000) := by
  have m : (5001:ℝ)*e≤10000*(boxBits e A:ℝ) := by exact_mod_cast widthMargin e A
  have e2 (b : ℕ) : ((2^b:ℕ):ℝ)=exp ((b:ℝ)*log 2) := by
    rw [Real.exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]; push_cast; rfl
  rw [e2,e2,←exp_nat_mul,←exp_sub,exp_le_exp]
  have h := mul_le_mul_of_nonneg_right m (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  push_cast
  linarith only [h]

theorem topRounding (N : ℕ) : 0<kTop N ∧ kTop N≤mainDegree N ∧
    N.size≤(2*kTop N)*(topBits N+2)+5 := by
  have d3 : 3≤mainDegree N := (ActualFieldDegree.rounding _).2.1
  have k : 0<kTop N ∧ kTop N≤mainDegree N := by unfold kTop;omega
  have kp : 0<2*kTop N := by omega
  have t := Nat.lt_mul_div_succ (N.size-5) kp
  have d : (N.size-5)/(2*kTop N)+1≤topBits N+2 := by unfold topBits;omega
  have paid := Nat.mul_le_mul_left (2*kTop N) d
  exact ⟨k.1,k.2,by omega⟩

theorem childLower (N : ℕ) : (topBits N:ℝ)≤8*(firstBits N:ℝ) := by
  let numerator := (5001/10000:ℝ)*topBits N+(5099/10000:ℝ)*baseBits N+interior*timeBits N
  have tp : 0<thetaTop N ∧ thetaTop N≤69/20 := by unfold thetaTop; split <;> norm_num
  have raw := (Nat.le_ceil (numerator/thetaTop N)).trans
    (Nat.cast_le.mpr (le_max_right (baseBits N) ⌈numerator/thetaTop N⌉₊))
  change _≤(firstBits N:ℝ) at raw
  have price := (div_le_iff₀ tp.1).mp raw
  have up := mul_le_mul_of_nonneg_left tp.2 (Nat.cast_nonneg (firstBits N))
  have iz : 0≤ interior := by norm_num [interior]
  dsimp only [numerator] at price
  linarith only [price,up,mul_nonneg iz (Nat.cast_nonneg (timeBits N) : (0:ℝ)≤timeBits N),
    (Nat.cast_nonneg (baseBits N) : (0:ℝ)≤baseBits N),(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)]

theorem childGrowth : ∀ᶠ N : ℕ in atTop,
    (D N)^(1/3:ℝ)*H N≤16*(firstBits N:ℝ)+9 := by
  have near := (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [near,geometry,eventually_gt_atTop (0:ℕ)] with N h g np
  let x := (D N)^(1/3:ℝ)
  have x1 : 1≤x := Real.one_le_rpow g.1 (by norm_num)
  have xp := zero_lt_one.trans_le x1
  have main : (mainDegree N:ℝ)≤x := by
    change (mainDegree N:ℝ)/x<1 at h; exact ((div_lt_one xp).mp h).le
  have cube : x^3=D N := by
    rw [←Real.rpow_natCast];dsimp only [x]
    rw [←Real.rpow_mul (zero_le_one.trans g.1)];norm_num
  have el : (D N)*lam N=log (N:ℝ) := div_mul_cancel₀ _ (zero_lt_one.trans_le g.2.1).ne'
  have r := topRounding N
  have kx := (Nat.cast_le.mpr r.2.1 : (kTop N:ℝ)≤mainDegree N).trans main
  have bits : (N.size:ℝ)≤(2*(kTop N:ℝ))*((topBits N:ℝ)+2)+5 := by exact_mod_cast r.2.2
  have cost := mul_le_mul (mul_le_mul_of_nonneg_left kx (by norm_num : (0:ℝ)≤2))
    (add_le_add_left (childLower N) 2) (by positivity) (by positivity)
  have ln := (InputDegreeScale.disparity N np).1
  have log2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (Nat.cast_nonneg N.size : (0:ℝ)≤N.size)
  apply le_of_mul_le_mul_left _ xp
  calc
    x*(x*H N) = x^3*lam N := by change x*(x*(x*lam N))=_;ring
    _ = log (N:ℝ) := cube ▸ el
    _ ≤ N.size := by linarith only [ln,log2]
    _ ≤ 2*x*(8*(firstBits N:ℝ)+2)+5 := bits.trans (add_le_add_left cost 5)
    _ ≤ x*(16*(firstBits N:ℝ)+9) := by nlinarith only [x1]

theorem absorbs (C : ℝ) : ∀ᶠ N : ℕ in atTop,
    C*H N+2*B N*log (D N) ≤ (firstBits N:ℝ)*log 2/5000 := by
  let x (N : ℕ) := (D N)^(1/3:ℝ)
  have xt : Tendsto x atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [xt.eventually_ge_atTop (160000*(|C|+2)),schedule 0,geometry,childGrowth] with N high sc geo child
  let HN := H N
  have x1 : 1≤x N := Real.one_le_rpow geo.1 (by norm_num)
  have h1 : 1≤HN := by
    change 1≤x N*lam N
    simpa only [one_mul] using mul_le_mul x1 geo.2.1 (by norm_num : (0:ℝ)≤1) (zero_le_one.trans x1)
  have logcost : 2*B N*log (D N)≤HN := by
    have power := sc.2.2.2.2.2.2.1
    have bound := sc.2.2.2.2.2.2.2.1
    change 2*B N*log (D N)≤H N
    have cheap := pow_le_pow_right₀ (by linarith only [sc.2.1] : 1≤L N) (by decide : 5≤16)
    linarith only [power,bound,cheap,pow_nonneg (by linarith only [sc.2.1] : 0≤L N) 5]
  have gain := mul_le_mul_of_nonneg_right high (zero_le_one.trans h1)
  change x N*HN ≤ 16*(firstBits N:ℝ)+9 at child
  have cl := mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans h1)
  have l2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  change C*HN+2*B N*log (D N)≤(firstBits N:ℝ)*log 2/5000
  change _≤x N*HN at gain
  have room : 160000*(|C| * HN+HN)+9≤160000*(|C|+2)*HN := by linarith only [h1]
  have budget : 10000*(|C| * HN+HN)≤(firstBits N:ℝ) := by linarith only [room,gain,child]
  calc
    _ ≤ |C| * HN+HN := add_le_add cl logcost
    _ ≤ (firstBits N:ℝ)/10000 := (le_div_iff₀ (by norm_num : (0:ℝ)<10000)).mpr (by linarith only [budget])
    _ = ((firstBits N:ℝ)*(1/2))/5000 := by ring
    _ ≤ (firstBits N:ℝ)*log 2/5000 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg _)) (by norm_num)

theorem firstOctavePrice (C : ℝ) : ∀ᶠ N : ℕ in atTop,
    exp (C*H N)*(((2^(firstBits N):ℕ):ℝ)/((2^(boxBits (firstBits N) (baseBits N)):ℕ):ℝ)^2) ≤
      (D N)^(-2*B N) := by
  filter_upwards [absorbs C,geometry] with N h g
  have p := mul_le_mul_of_nonneg_left (widthPrice (firstBits N) (baseBits N)) (exp_pos (C*H N)).le
  rw [←exp_add] at p
  rw [rpow_def_of_pos (zero_lt_one.trans_le g.1)]
  exact p.trans (exp_le_exp.mpr (by linarith only [h]))

def childY (N : ℕ) := 2^firstBits N
def parentV (N : ℕ) := 2^boxBits (topBits N) (baseBits N)
def childV (N : ℕ) := 2^boxBits (firstBits N) (baseBits N)

/-- Input-to-debit conclusion for the true failed labels in the worked
case. The last scale hypothesis is the reference weight per source point. -/
theorem failedChildDebit (C : ℝ) : ∀ᶠ N : ℕ in atTop,
    ∀(u : Sampler) (P P' Q r : ℕ) (f : Fin (mainDegree N+1)→ℤ) (w : ℝ)
      (keep : List (Option ℤ) → (q : InOctave (childY N)) → Option ℤ → ZMod q.val → ℕ → ℕ → Prop),
    P*P'=N → P.Prime → P'.Prime → Q.Prime →
    4≤childY N → childY N≤parentV N → childY N≤u.σ → (childY N:ℝ)≤exp ((u.j:ℝ)^2) →
    childY N<P → childY N<P' → childY N<Q →
    (∑ i : Fin (mainDegree N+1),f i*(r:ℤ)^(i:ℕ)*(Q:ℤ)^(mainDegree N-i.val))=N →
    0≤w → w*(parentV N:ℝ)^2≤exp (C*H N) →
    debit u (childY N) (parentV N) (childV N) Q r f w keep ≤ (D N)^(-2*B N) := by
  filter_upwards [firstOctavePrice C] with N ratio
  intro u P P' Q r f w keep pair p p' prime four yv wide small yp yp' yQ anchor wz paid
  have cp : 0<childV N := by dsimp [childV]; positivity
  have base := originalLaw u cp four yv wide small p p' prime yp yp' yQ f (anchor.trans (congrArg (fun n : ℕ => (n:ℤ)) pair.symm)) w wz keep
  have cz : 0≤(childY N:ℝ)/(childV N:ℝ)^2 := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have limit : w*(parentV N:ℝ)^2*((childY N:ℝ)/(childV N:ℝ)^2) ≤ (D N)^(-2*B N) :=
    (mul_le_mul_of_nonneg_right paid cz).trans ratio
  exact base.trans (calc
    _ = (3/8:ℝ)*(w*(parentV N:ℝ)^2*((childY N:ℝ)/(childV N:ℝ)^2)) := by ring
    _ ≤ w*(parentV N:ℝ)^2*((childY N:ℝ)/(childV N:ℝ)^2) :=
      mul_le_of_le_one_left (mul_nonneg (mul_nonneg wz (sq_nonneg _)) cz) (by norm_num)
    _ ≤ _ := limit)

end FifthWindowCase
#print axioms FifthWindowCase.emptyChild
#print axioms FifthWindowCase.parentBound
#print axioms FifthWindowCase.boundedCap
#print axioms FifthWindowCase.onePrime
#print axioms FifthWindowCase.octaveBound
#print axioms FifthWindowCase.originalLaw
#print axioms FifthWindowCase.widthPrice
#print axioms FifthWindowCase.firstOctavePrice
#print axioms FifthWindowCase.failedChildDebit
