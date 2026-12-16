module

public import OriginalFieldLaw
public import DyadicSearchTape
public import OriginalSignedRootTape

@[expose] public section

/-! Astra 6.2. Turn the original bounded fair-bit coefficient experiment into
the finite law consumed by the marked same-field descent. -/
noncomputable section
namespace OriginalFiniteCoefficientLaw
open Finset Real FiniteExpectation OriginalFieldLaw DyadicCoefficientDraw FiniteGaussianCost
open BoundedGaussian FiniteGaussianRoot
open scoped BigOperators Classical
set_option maxHeartbeats 1000000

def prob (σ j : ℕ) (a : ℤ) : ℝ := (weight σ j a:ℝ)/proposalSize σ j
def rate (σ j : ℕ) := ∑a∈points σ j,prob σ j a
def choices (σ j : ℕ) : Finset (Option ℤ) := insert none ((points σ j).image some)

private theorem proposalPositive (σ j : ℕ) : 0<(proposalSize σ j:ℝ) := by
  unfold proposalSize
  positivity

private theorem weightUnit {σ j : ℕ} (sp : 0<σ) {a : ℤ} (ha : a∈points σ j) :
    0≤(weight σ j a:ℝ) ∧ (weight σ j a:ℝ)≤1 := by
  have w := weights sp ha
  have g : GaussianFibres.gaussian σ a≤1 := exp_le_one_iff.mpr (by
    unfold GaussianFibres.gaussian at *
    nlinarith only [mul_nonneg Real.pi_pos.le (sq_nonneg ((a:ℝ)/σ))])
  exact ⟨w.1,(sub_nonneg.mp w.2.1).trans g⟩

private theorem rateUnit {σ j : ℕ} (sp : 0<σ) (jp : 0<j) : 0≤rate σ j ∧ rate σ j≤1 := by
  have pr := proposalPositive σ j
  have sz : ((points σ j).card:ℝ)≤proposalSize σ j := by exact_mod_cast (proposal_bounds sp jp).1
  have sum := sum_le_sum (fun a (ha : a∈points σ j) => (weightUnit sp ha).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at sum
  unfold rate prob
  simp only [←Finset.sum_div]
  exact ⟨div_nonneg (sum_nonneg fun a ha => (weightUnit sp ha).1) pr.le,
    (div_le_one pr).mpr (sum.trans sz)⟩

def takeWeight (σ j : ℕ) : ℕ→Option ℤ→ℝ
  | 0, z => if z=none then 1 else 0
  | k+1,z => z.elim 0 (prob σ j)+(1-rate σ j)*takeWeight σ j k z

theorem pointWeights {σ j : ℕ} (sp : 0<σ) (jp : 0<j) (k : ℕ) :
    ∀z∈choices σ j,0≤takeWeight σ j k z := by
  induction k with
  | zero => intro z _; simp only [takeWeight]; split <;> norm_num
  | succ k ih =>
    intro z hz
    have h : 0≤z.elim 0 (prob σ j) := by
      cases z with
      | none => exact le_rfl
      | some a =>
        have ha : a∈points σ j := by simpa [choices] using hz
        exact div_nonneg (weightUnit sp ha).1 (proposalPositive σ j).le
    exact add_nonneg h (mul_nonneg (sub_nonneg.mpr (rateUnit sp jp).2) (ih z hz))

private theorem supportSum (σ j : ℕ) (g : Option ℤ→ℝ) :
    (∑z∈choices σ j,z.elim 0 (prob σ j)*g z)=∑a∈points σ j,prob σ j a*g (some a) := by
  rw [choices,sum_insert (by simp),Option.elim_none,zero_mul,zero_add]
  rw [sum_image (fun a _ b _ h => Option.some.inj h)]
  rfl

theorem attemptMean (σ j k : ℕ) (f : Option ℤ→ℝ) :
    (∑z∈choices σ j,takeWeight σ j k z*f z)=
      SamplerTransfer.draw (points σ j) (fun a => (weight σ j a:ℝ)) (proposalSize σ j) k f := by
  induction k with
  | zero =>
    rw [SamplerTransfer.draw,trial]
    rw [choices,sum_insert (by simp)]
    simp only [takeWeight,if_true,one_mul]
    have zero : (∑x∈(points σ j).image some,(if x=(none : Option ℤ) then (1:ℝ) else 0)*f x)=0 :=
      sum_eq_zero (fun x hx => by obtain ⟨a,_,rfl⟩ := mem_image.mp hx; simp)
    rw [zero,add_zero]
  | succ k ih =>
    have split (z : Option ℤ) : takeWeight σ j (k+1) z*f z=
        z.elim 0 (prob σ j)*f z+(1-rate σ j)*(takeWeight σ j k z*f z) := by
      rw [takeWeight]; ring
    simp_rw [split]
    rw [sum_add_distrib,supportSum,←mul_sum,ih]
    conv_rhs => rw [SamplerTransfer.draw,trial,←SamplerTransfer.draw]
    have rateEq : rate σ j=(∑a∈points σ j,(weight σ j a:ℝ))/proposalSize σ j := by
      rw [rate,Finset.sum_div];rfl
    rw [←rateEq,Finset.sum_div]
    apply congrArg (fun a => a+(1-rate σ j)*SamplerTransfer.draw
      (points σ j) (fun z => (weight σ j z:ℝ)) (proposalSize σ j) k f)
    apply sum_congr rfl
    intro a _
    exact div_mul_eq_mul_div _ _ _

theorem drawOne (σ j k : ℕ) :
    SamplerTransfer.draw (points σ j) (fun a => (weight σ j a:ℝ)) (proposalSize σ j) k (fun _ => 1)=1 := by
  unfold SamplerTransfer.draw
  simp only [mul_one]
  generalize (∑ z ∈ points σ j,(weight σ j z:ℝ))/(proposalSize σ j:ℝ)=r
  induction k with
  | zero => rfl
  | succ k ih => rw [trial,ih];ring

def coordinate (σ j : ℕ) (sp : 0<σ) (jp : 0<j) : Law (Option ℤ) where
  support := choices σ j
  weight := takeWeight σ j (j^24)
  positive := pointWeights sp jp _
  total := by
    have m := attemptMean σ j (j^24) (fun _ => 1)
    simpa only [mul_one,drawOne] using m

def push {α β : Type*} (p : Law α) (f : α→β) : Law β where
  support := p.support.image f
  weight b := ∑a∈p.support.filter (fun a => f a=b),p.weight a
  positive _ _ := sum_nonneg (fun a ha => p.positive a (mem_filter.mp ha).1)
  total := (sum_fiberwise_of_maps_to (fun _ ha => mem_image_of_mem f ha) p.weight).trans p.total

private theorem pushMean {α β : Type*} (p : Law α) (f : α→β) (g : β→ℝ) :
    (push p f).mean g=p.mean (g∘f) := by
  unfold push Law.mean
  dsimp only
  simp_rw [sum_mul]
  have part (b) : (∑a∈p.support.filter (fun a => f a=b),p.weight a*g b)=
      ∑a∈p.support.filter (fun a => f a=b),p.weight a*g (f a) := by
    exact sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])
  simp_rw [part]
  exact sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem f ha) _

def empty : Law (List (Option ℤ)) where
  support := {[]}
  weight := fun _ => 1
  positive := fun _ _ => zero_le_one
  total := sum_singleton _ _

def vectors (σ j : ℕ) (sp : 0<σ) (jp : 0<j) : ℕ→Law (List (Option ℤ))
  | 0 => empty
  | d+1 => push (joint (coordinate σ j sp jp) (fun _ => vectors σ j sp jp d))
      (fun xs => xs.1::xs.2)

theorem original (σ j : ℕ) (sp : 0<σ) (jp : 0<j) (d : ℕ) (f : List (Option ℤ)→ℝ) :
    (vectors σ j sp jp d).mean f=DyadicCoefficientDraw.tape σ j d f := by
  unfold DyadicCoefficientDraw.tape
  induction d generalizing f with
  | zero => simp [vectors,empty,Law.mean,SamplerTransfer.vector]
  | succ d ih =>
    rw [vectors,pushMean,jointMean,SamplerTransfer.vector]
    simp_rw [Function.comp_def,ih]
    apply attemptMean

open FieldIncidences

def completedForm {n : ℕ} (Q r : ℕ) (f : Form (n+2)) (xs : List (Option ℤ)) : Form (n+2) :=
  if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  then FifthIncoming.sampledForm Q r f xs
  else fun i => if i.val=0 then 1 else 0

private theorem constantNoRoot {n q : ℕ} [Fact q.Prime] (s : ℕ) :
    ¬isRoot ((fun i => if i.val=0 then 1 else 0) : Form (n+2)) q s := by
  unfold isRoot
  rw [Fin.sum_univ_succ]
  simp [Fin.val_succ]

theorem sameMaskedTest {n q Q r : ℕ} [Fact q.Prime] (f : Form (n+2)) (s : ZMod q)
    (F : (Fin (n+2)→ℤ)→ℝ) :
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let mask := fun xs => isRoot (completedForm Q r f xs) q s.val
    keep mask (fun xs => F (PhysicalFiniteSampler.decode (n+2) xs)) =
      DyadicSearchLaw.completed (R.indicator F) := by
  intro R mask
  funext xs
  change (if isRoot (completedForm Q r f xs) q s.val
    then F (PhysicalFiniteSampler.decode (n+2) xs) else 0) =
    DyadicSearchLaw.completed (R.indicator F) xs
  unfold DyadicSearchLaw.completed completedForm
  by_cases h : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  · rw [if_pos h,if_pos h]
    have m : isRoot (FifthIncoming.sampledForm Q r f xs) q s.val ↔
        PhysicalFiniteSampler.decode (n+2) xs∈R :=
      Iff.of_eq (congrArg (fun t => isRoot (FifthIncoming.sampledForm Q r f t) q s.val) h)
    rw [m]
    rfl
  · rw [if_neg h,if_neg h,if_neg (constantNoRoot s.val)]

theorem physicalRoot {n q Q r : ℕ} [Fact q.Prime] (j σ : ℕ) (jl : 64≤j) (sp : 0<σ)
    (degree : n+2≤j) (qj : q≤2^j) (odd : 2<q) (f : Form (n+2)) (s : ZMod q)
    (ad : FifthIncoming.admissible q Q r s) (flat : 2≤(σ:ℝ)/q)
    (wide : log (1024*((n+2:ℕ):ℝ)+1024)≤Real.pi*((σ:ℝ)/q)^2)
    (F : (Fin (n+2)→ℤ)→ℝ) (F1 : ∀c,|F c|≤1) :
    let C := vectors σ j sp (by omega) (n+2)
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let root := fun xs => isRoot (completedForm Q r f xs) q s.val
    let Y := fun xs => F (PhysicalFiniteSampler.decode (n+2) xs)
    1/(4*(q:ℝ))≤C.prob root ∧ (q:ℝ)*C.prob root≤3 ∧
    |(conditioned C root).mean Y-FibreWeights.conditioned (CoefficientLaw.raw σ) id R F|≤
      16*(q:ℝ)*exp (-(j:ℝ)^10) := by
  intro C R root Y
  have comparison := OriginalSignedRootTape.affineRoot j σ jl sp degree qj odd f s ad flat wide F F1
  have joint (G : (Fin (n+2)→ℤ)→ℝ) :
      C.mean (keep root (fun xs => G (PhysicalFiniteSampler.decode (n+2) xs))) =
      DyadicCoefficientDraw.tape σ j (n+2) (DyadicSearchLaw.completed (R.indicator G)) := by
    rw [sameMaskedTest f s G]
    exact original σ j sp (by omega) _ _
  have mass : C.prob root=OriginalSignedRootTape.finiteMass j σ R := joint (fun _ => 1)
  have cp : 0<C.prob root := by
    rw [mass]
    exact (by positivity : 0<1/(4*(q:ℝ))).trans_le comparison.1
  have cond : (conditioned C root).mean Y=OriginalSignedRootTape.finiteMean j σ R F := by
    have integr := (conditionalIntegral C root Y).trans (joint F)
    unfold OriginalSignedRootTape.finiteMean
    rw [←mass,←integr]
    exact (mul_div_cancel_left₀ _ cp.ne').symm
  rw [mass,cond]
  exact comparison

/-- The likelihood bound includes the excluded slope and the failed draw
branch, so it applies before any rational exceptional event is removed. -/
theorem rootBound {n q Q r N : ℕ} [Fact q.Prime] (j σ : ℕ) (jl : 64≤j) (sp : 0<σ)
    (degree : n+2≤j) (qj : q≤2^j) (odd : 2<q) (f : Form (n+2)) (s : ZMod q)
    (Qq : Q.Coprime q) (Nq : ¬q∣N) (anchor : evaluation f (r,Q)=(N:ℤ))
    (flat : 2≤(σ:ℝ)/q) (wide : log (1024*((n+2:ℕ):ℝ)+1024)≤Real.pi*((σ:ℝ)/q)^2) :
    (q:ℝ)*(vectors σ j sp (by omega) (n+2)).prob
      (fun xs => isRoot (completedForm Q r f xs) q s.val)≤3 := by
  by_cases ad : FifthIncoming.admissible q Q r s
  · exact (physicalRoot j σ jl sp degree qj odd f s ad flat wide (fun _ => 0) (by norm_num)).2.1
  · have none (xs : List (Option ℤ)) : ¬isRoot (completedForm Q r f xs) q s.val := by
      by_cases h : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
      · intro hit
        rw [completedForm,if_pos h] at hit
        have len : xs.length=n+2 := by rw [h]; simp [VectorCoefficientLaw.listed]
        exact ad (FifthIncomingPublic.completedRootAdmissible f Qq Nq anchor s xs len hit)
      · rw [completedForm,if_neg h]
        exact constantNoRoot _
    let C := vectors σ j sp (by omega) (n+2)
    have zero : C.prob (fun xs => isRoot (completedForm Q r f xs) q s.val)=0 := by
      change C.mean (fun xs => if isRoot (completedForm Q r f xs) q s.val then 1 else 0)=0
      simp only [none,if_false,Law.mean_const]
    change (q:ℝ)*C.prob (fun xs => isRoot (completedForm Q r f xs) q s.val)≤3
    rw [zero,mul_zero]
    norm_num

end OriginalFiniteCoefficientLaw
#print axioms OriginalFiniteCoefficientLaw.original
#print axioms OriginalFiniteCoefficientLaw.physicalRoot
#print axioms OriginalFiniteCoefficientLaw.rootBound
