module

public import FiniteGaussianCost

@[expose] public section

/-! Astra 6.2. Normalization of the actual rounded and capped proposal
law after any root event with the certified index lower bound. -/
noncomputable section
namespace FiniteGaussianRoot
open Real Finset RootLikelihood SamplerTransfer FiniteGaussianCost BoundedGaussian GaussianFibres
open scoped BigOperators Classical

theorem ordered (S : Finset ℤ) (w : ℤ→ℝ) (M : ℝ) (k : ℕ) (z : 0<M)
    (wz : ∀a∈S,0≤w a) (cap : (∑a∈S,w a)≤M)
    (f g : Option ℤ→ℝ) (fg : ∀a,f a≤g a) : draw S w M k f≤draw S w M k g := by
  let rate := (∑a∈S,w a)/M
  have r1 : rate≤1 := (div_le_one z).mpr cap
  have step := div_le_div_of_nonneg_right (sum_le_sum (s:=S) (fun a ha => mul_le_mul_of_nonneg_left (fg (some a)) (wz a ha))) z.le
  induction k with
  | zero => exact fg none
  | succ k ih =>
    exact add_le_add step (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr r1))

theorem listOrdered (P : (Option ℤ→ℝ)→ℝ) (ord : ∀ f g,(∀a,f a≤g a) → P f≤P g)
    (d : ℕ) (f g : List (Option ℤ)→ℝ) (fg : ∀s,f s≤g s) : vector P d f≤vector P d g := by
  induction d generalizing f g with
  | zero => exact fg []
  | succ d ih => exact ord _ _ (fun a => ih _ _ (fun xs => fg (a::xs)))

theorem price {j I : ℝ} (big : 64≤j) (ip : 0<I) (index : I≤exp (j^2)) :
    4*I*exp (-(j^10))≤exp (-(j^9)) := by
  have j1 : 1≤j := by linarith only [big]
  have jz := zero_le_one.trans j1
  have lp := log_le_log ip index
  rw [log_exp] at lp
  have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have cmp := pow_le_pow_right₀ j1 (by decide : 2≤9)
  have jh := mul_le_mul_of_nonneg_right big (pow_nonneg jz 9)
  have jb : 1≤j^9 := one_le_pow₀ (n := _) j1
  rw [←exp_log (mul_pos (by norm_num : (0:ℝ)<4) ip),←exp_add,log_mul (by norm_num) ip.ne']
  apply exp_le_exp.mpr;nlinarith only [lp,lg,cmp,jh,jb]

def mask (r : List (Option ℤ)→Prop) (f : List (Option ℤ)→ℝ) (s : List (Option ℤ)) := if r s then f s else 0

theorem conditional (j σ d : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d≤j)
    (w : ℤ→ℝ) (M : ℝ) (M0 : (points σ j).card≤M) (M1 : M≤6*(radius σ j:ℝ))
    (nz : ∀a∈points σ j,0≤w a)
    (rounds : ∀a∈points σ j,0≤gaussian σ a-w a ∧ gaussian σ a-w a≤precision j)
    (I : ℝ) (ip : 0<I) (imax : I≤exp ((j:ℝ)^2)) (r : List (Option ℤ)→Prop)
    (f : List (Option ℤ)→ℝ) (test : ∀s,0≤f s ∧ f s≤1) :
    let Q := vector (draw (points σ j) w M (j^24)) d
    let P := vector (ideal σ) d
    let R := mask r (fun _ => 1)
    1/(2*I)≤P R → 0<Q R ∧ |Q (mask r f)/Q R-P (mask r f)/P R|≤exp (-((j:ℝ)^9)) := by
  intro Q P R lower
  let δ := exp (-((j:ℝ)^10))
  have dp : 0<δ := exp_pos _
  have gz : 0<2*I := by linarith only [ip]
  have pp := (one_div_pos.mpr gz).trans_le lower
  have rh (s) : 0≤R s ∧ R s≤1 := by dsimp only [R,mask];split <;> norm_num
  have fh (s) : 0≤mask r f s ∧ mask r f s≤1 := by dsimp only [mask];split <;> simp_all [test]
  have joint := product j σ d jl sp dj w M M0 M1 nz rounds (mask r f) fh
  have mass := product j σ d jl sp dj w M M0 M1 nz rounds R rh
  change |Q R-P R|≤δ at mass
  have cost := price (by exact_mod_cast jl : (64:ℝ)≤j) ip imax
  have unit := exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j) 9))
  change 4*I*δ≤_ at cost
  have sd : δ<1/(2*I) := (lt_div_iff₀ gz).mpr (by nlinarith only [cost,unit])
  have qp : 0<Q R := by linarith only [(abs_le.mp mass).1,sd,lower]
  let S := points σ j
  have max1 (a : ℤ) : gaussian σ a≤1 := exp_le_one_iff.mpr (by nlinarith only [mul_nonneg Real.pi_pos.le (sq_nonneg ((a:ℝ)/σ))])
  have cap : (∑a∈S,w a)≤M := ((sum_le_sum (s:=S) (fun a ha => (sub_nonneg.mp (rounds a ha).1).trans (max1 a))).trans_eq (by simp [S])).trans M0
  have mem : (0:ℤ)∈S := by simp [S,points]
  have Mpos := (Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem⟩) : (0:ℝ)<S.card).trans_le M0
  have b0 := (vectorRange _ (fun f hf => boundedDraw S w M (j^24) Mpos nz cap hf) d _ fh).1
  have bQ := listOrdered _ (ordered S w M (j^24) Mpos nz cap) d (mask r f) R (fun s => by
    dsimp only [R,mask];split <;> simp_all [test])
  have cond := BoundedGaussian.condition pp qp b0 bQ joint mass
  have bound := div_le_div_of_nonneg_left (by linarith only [dp] : 0≤2*δ) (one_div_pos.mpr gz) lower
  have eq : 2*δ/(1/(2*I))=4*I*δ := by field_simp <;> ring
  exact ⟨qp,cond.trans (bound.trans (eq ▸ cost))⟩
end FiniteGaussianRoot
#print axioms FiniteGaussianRoot.conditional
