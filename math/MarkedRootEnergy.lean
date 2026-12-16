module

public import SameFieldMeasure

@[expose] public section

/-! Astra 6.2. Squared norms and selection on the unnormalised marked-root
measure. The density may vanish and no event is independent of the observations. -/
noncomputable section
namespace MarkedRootEnergy
open Finset FiniteExpectation OriginalFieldLaw
open scoped BigOperators Classical
variable {Ω E F ι : Type*} [DecidableEq ι]

def integral (p : Law Ω) (w f : Ω→ℝ) := p.mean (fun x => w x*f x)
def size (p : Law Ω) (w : Ω→ℝ) (A : Ω→Prop) :=
  integral p w (fun x => if A x then 1 else 0)
def lift (w f : Ω→ℝ) (x : Ω) := Real.sqrt (w x)*f x

theorem squareLift (p : Law Ω) (w f : Ω→ℝ) (nz : ∀x∈p.support,0≤w x) :
    p.mean (fun x => (lift w f x)^2)=integral p w (fun x => (f x)^2) := by
  apply p.congr;intro x hx
  rw [lift,mul_pow,Real.sq_sqrt (nz x hx)]

theorem mono (p : Law Ω) (w f g : Ω→ℝ) (nz : ∀x∈p.support,0≤w x)
    (h : ∀x∈p.support,f x≤g x) : integral p w f≤ integral p w g :=
  p.mono (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (nz x hx))

theorem scale (p : Law Ω) (w f : Ω→ℝ) (a : ℝ) :
    integral p w (fun x => a*f x)=a*integral p w f := by
  unfold integral
  rw [←p.mean_scale]
  exact p.congr (fun _ _ => by ring)

theorem plus (p : Law Ω) (w f g : Ω→ℝ) :
    integral p w (fun x => f x+g x)=integral p w f+integral p w g := by
  unfold integral
  simp only [mul_add,p.mean_add]

theorem sqScale (p : Law Ω) (w f : Ω→ℝ) (a : ℝ) :
    integral p w (fun x => (a*f x)^2)=a^2*integral p w (fun x => (f x)^2) := by
  simp only [mul_pow,scale]

theorem sqAdd (p : Law Ω) (w f g : Ω→ℝ) (nz : ∀x∈p.support,0≤w x) {a b : ℝ}
    (az : 0≤a) (bz : 0≤b)
    (hf : integral p w (fun x => (f x)^2)≤a^2)
    (hg : integral p w (fun x => (g x)^2)≤b^2) :
    integral p w (fun x => (f x+g x)^2)≤(a+b)^2 := by
  rw [←squareLift p w _ nz] at hf hg ⊢
  simpa only [lift,mul_add] using StrongConcentration.addSquare p (lift w f) (lift w g) az bz hf hg

theorem sqSum (p : Law Ω) (w : Ω→ℝ) (S : Finset ι) (f : ι→Ω→ℝ) (a : ι→ℝ)
    (nz : ∀x∈p.support,0≤w x) (az : ∀i∈S,0≤a i)
    (hf : ∀i∈S,integral p w (fun x => (f i x)^2)≤(a i)^2) :
    integral p w (fun x => (∑i∈S,f i x)^2)≤(∑i∈S,a i)^2 := by
  rw [←squareLift p w _ nz]
  have all := SameFieldMeasure.sumSquares p S (fun i => lift w (f i)) a az
    (fun i hi => (squareLift p w (f i) nz).symm ▸ hf i hi)
  simpa only [lift,mul_sum] using all

theorem masked (p : Law Ω) (w f : Ω→ℝ) (A : Ω→Prop) (nz : ∀x∈p.support,0≤w x) :
    integral p w (keep A f)≤Real.sqrt (size p w A)*Real.sqrt (integral p w (fun x => (f x)^2)) := by
  let χ := fun x => if A x then (1:ℝ) else 0
  have expr : integral p w (keep A f)=p.mean (fun x => lift w χ x * lift w f x) := by
    apply p.congr;intro x hx
    dsimp only [lift,χ]
    rw [show Real.sqrt (w x)*(if A x then 1 else 0)*(Real.sqrt (w x)*f x)=
      (Real.sqrt (w x))^2*((if A x then 1 else 0)*f x) by ring,Real.sq_sqrt (nz x hx)]
    by_cases h : A x <;> simp [keep,h]
  have sqχ : p.mean (fun x => (lift w χ x)^2)=size p w A := by
    rw [squareLift p w χ nz]
    apply p.congr;intro x _
    by_cases h : A x <;> simp [χ,h]
  rw [expr,←sqχ,←squareLift p w f nz]
  exact p.cs _ _

theorem selection (p : Law Ω) (w I : Ω→ℝ) (A : Ω→Prop) (nz : ∀x∈p.support,0≤w x)
    {cap err : ℝ} (ez : 0≤err) (energy : integral p w (fun x => (max (I x-cap) 0)^2)≤err^2) :
    integral p w (keep A I)≤cap*size p w A+Real.sqrt (size p w A)*err := by
  let χ := fun x => if A x then (1:ℝ) else 0
  let excess := fun x => max (I x-cap) 0
  have point (x) (_ : x∈p.support) : keep A I x≤cap*χ x+keep A excess x := by
    by_cases h : A x
    · simp only [keep,h,χ,excess,if_true,mul_one]
      linarith only [le_max_left (I x-cap) 0]
    · simp [keep,h,χ]
  have split := mono p w _ _ nz point
  rw [plus,scale] at split
  exact split.trans (add_le_add_right ((masked p w excess A nz).trans
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_left ez).mpr energy) (Real.sqrt_nonneg _))) _)

/-- The actual marked measure represented as a reweighting of the original
environment followed by its exact conditional coefficient draw. -/
theorem original (p : Law E) (c : E→Law F) (R : E→F→Prop) (q : ℝ) (f : Tape E F→ℝ) :
    let P := fun e => conditioned (c e) (R e)
    let w := fun z : Tape E F => density q c R z.1
    integral (joint p P) w f=q*SameFieldMeasure.raw p c R f := by
  intro P w
  rw [integral,jointMean,SameFieldMeasure.rawIntegral]
  apply p.congr;intro e _
  exact (P e).mean_scale (density q c R e) (fun v => f ⟨e,v⟩)

end MarkedRootEnergy
#print axioms MarkedRootEnergy.sqSum
#print axioms MarkedRootEnergy.selection
#print axioms MarkedRootEnergy.original
