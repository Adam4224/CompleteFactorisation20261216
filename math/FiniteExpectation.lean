module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Finite real expectations for the bounded coefficient sampler,
its conditioned root laws and deterministic sums over a set of eligible points. -/
noncomputable section
namespace FiniteExpectation
open Finset
open scoped BigOperators Classical

structure Law (Ω : Type*) where
  support : Finset Ω
  weight : Ω → ℝ
  positive : ∀ i∈support, 0≤weight i
  total : ∑ i∈support,weight i=1

namespace Law
variable {Ω : Type*} (p : Law Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ i∈p.support,p.weight i*f i
def prob (event : Ω → Prop) : ℝ := p.mean (fun i => if event i then 1 else 0)

theorem mean_const (k : ℝ) : p.mean (fun _ => k)=k := by
  rw [mean,←sum_mul,p.total,one_mul]

theorem mono {f g : Ω → ℝ} (h : ∀ i∈p.support,f i≤g i) : p.mean f≤p.mean g :=
  sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (p.positive i hi))

theorem mean_nonneg {f : Ω → ℝ} (h : ∀i∈p.support,0≤f i) : 0≤p.mean f :=
  sum_nonneg (fun i hi => mul_nonneg (p.positive i hi) (h i hi))

theorem congr {f g : Ω → ℝ} (h : ∀i∈p.support,f i=g i) : p.mean f=p.mean g :=
  sum_congr rfl (fun i hi => congrArg (fun z => p.weight i*z) (h i hi))

theorem mean_add (f g : Ω → ℝ) : p.mean (fun i => f i+g i)=p.mean f+p.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem mean_sub (f g : Ω → ℝ) : p.mean (fun i => f i-g i)=p.mean f-p.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mean_scale (a : ℝ) (f : Ω → ℝ) : p.mean (fun i => a*f i)=a*p.mean f := by
  simp only [mean,mul_sum]
  apply sum_congr rfl; intro i _; ring

theorem mean_sum (s : Finset α) (f : α → Ω → ℝ) :
    p.mean (fun i => ∑ j∈s,f j i)=∑ j∈s,p.mean (f j) := by
  simp only [mean,mul_sum]
  exact sum_comm

theorem abs_mean (f : Ω → ℝ) : |p.mean f|≤p.mean (fun i => |f i|) := by
  apply (abs_sum_le_sum_abs _ _).trans_eq
  apply sum_congr rfl;intro i hi
  rw [abs_mul,abs_of_nonneg (p.positive i hi)]

theorem cs (f g : Ω → ℝ) :
    p.mean (fun i => f i*g i) ≤ Real.sqrt (p.mean (fun i => (f i)^2))*
      Real.sqrt (p.mean (fun i => (g i)^2)) := by
  let a := fun i => Real.sqrt (p.weight i)*f i
  let b := fun i => Real.sqrt (p.weight i)*g i
  have term (i) (hi : i∈p.support) : a i*b i=p.weight i*(f i*g i) := by
    dsimp [a,b]; rw [show Real.sqrt (p.weight i)*f i*(Real.sqrt (p.weight i)*g i) =
      (Real.sqrt (p.weight i))^2*(f i*g i) by ring,Real.sq_sqrt (p.positive i hi)]
  have sq (h : Ω → ℝ) : ∑ i∈p.support,(Real.sqrt (p.weight i)*h i)^2=p.mean (fun i => (h i)^2) :=
    sum_congr rfl (fun i hi => by rw [mul_pow,Real.sq_sqrt (p.positive i hi)])
  have bound := Real.sum_mul_le_sqrt_mul_sqrt p.support a b
  rw [sum_congr rfl term,show (∑ i∈p.support,(a i)^2)=_ from sq f,
    show (∑ i∈p.support,(b i)^2)=_ from sq g] at bound
  exact bound

theorem jensen (n : ℕ) (f : Ω→ℝ) (h : ∀ i∈p.support,0≤f i) :
    (p.mean f)^n≤p.mean (fun i => (f i)^n) := by
  have mem (i) (hi : i∈p.support) : f i∈Set.Ici (0:ℝ) := h i hi
  simpa only [mean,smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) n).map_sum_le p.positive p.total mem

theorem abs_jensen (n : ℕ) (f : Ω → ℝ) :
    |p.mean f|^n ≤ p.mean (fun i => |f i|^n) :=
  (pow_le_pow_left₀ (abs_nonneg _) (p.abs_mean f) n).trans (p.jensen n _ (fun _ _ => abs_nonneg _))

theorem prob_mono {A B : Ω→Prop} (h : ∀i∈p.support,A i → B i) : p.prob A≤p.prob B := by
  apply p.mono;intro i hi
  by_cases a : A i
  · simp only [a,h i hi a,if_true,le_refl]
  · simp only [a,if_false];split <;> norm_num

theorem union (A B : Ω→Prop) : p.prob (fun i => A i ∨ B i) ≤ p.prob A+p.prob B := by
  unfold prob;rw [←mean_add];apply p.mono;intro i _
  by_cases a : A i <;> by_cases b : B i <;> simp [a,b]

theorem markov (f : Ω→ℝ) {a : ℝ} (ap : 0<a) (n : ℕ) :
    p.prob (fun i => a < |f i|) ≤ p.mean (fun i => |f i|^n)/a^n := by
  apply (le_div_iff₀ (pow_pos ap n)).2
  rw [mul_comm,prob,←mean_scale];apply p.mono;intro i _
  split
  next hit => rw [mul_one];exact pow_le_pow_left₀ ap.le hit.le n
  next => rw [mul_zero];exact pow_nonneg (abs_nonneg _) _

theorem swap (q : Law Γ) (f : Ω → Γ → ℝ) :
    p.mean (fun ω => q.mean (f ω))=q.mean (fun j => p.mean (fun ω => f ω j)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro i _
  ring

theorem mean_square (s : Finset α) (f : α → Ω → ℝ) :
    p.mean (fun i => (∑ j∈s,f j i)^2) =
      ∑ j∈s,∑ k∈s,p.mean (fun i => f j i*f k i) := by
  have expand (i) : (∑ j∈s,f j i)^2=∑ j∈s,∑ k∈s,f j i*f k i := by
    rw [pow_two,sum_mul];simp only [mul_sum]
  simp only [expand,mean_sum]

def normalized (s : Finset α) (c : α → ℝ) (cz : ∀i∈s,0≤c i) (nonempty : 0<∑i∈s,c i) : Law α where
  support := s
  weight i := c i/(∑j∈s,c j)
  positive i hi := div_nonneg (cz i hi) nonempty.le
  total := by rw [←sum_div,div_self nonempty.ne']

theorem uniform_tape (s : Finset Ω) (h : s.Nonempty) :
    let p := normalized s (fun _ => (1:ℝ)) (fun _ _ => zero_le_one) (by
      simpa only [sum_const,nsmul_eq_mul,mul_one] using (Nat.cast_pos.mpr (card_pos.mpr h) : (0:ℝ)<s.card))
    ∀ f, p.mean f = (∑i∈s,f i)/(s.card:ℝ) := by
  intro q f
  dsimp only [q,normalized,mean]
  simp only [sum_const,nsmul_eq_mul,mul_one,one_div,←mul_sum,div_eq_inv_mul]

end Law
end FiniteExpectation
#print axioms FiniteExpectation.Law.jensen
#print axioms FiniteExpectation.Law.markov
#print axioms FiniteExpectation.Law.mean_square
#print axioms FiniteExpectation.Law.uniform_tape
