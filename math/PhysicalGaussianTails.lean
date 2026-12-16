module

public import PhysicalCoefficientLaw

@[expose] public section

/-! Astra 6.2. Tails and small-value strips for the full phase mixture,
with the Gaussian normalizer on the actual root fibre. -/
noncomputable section
namespace PhysicalGaussianTails
open Finset FibreWeights PhysicalCoefficientGrid GaussianMarginals GaussianPair GaussianSlice
open CoefficientPhaseLattice CoefficientRectangles BinaryCoefficientLaw
open scoped Classical BigOperators

def odds {α : Type*} (w : α→ℝ) (A : Set α) := (∑'i : A,w i.val)/(∑'i,w i)

theorem unionBound {α : Type*} (w : α→ℝ) (ws : Summable w) (wn : ∀i,0≤w i) (A B : Set α) :
    odds w (A∪B)≤odds w A+odds w B := by
  have bound (i) : (A∪B).indicator w i≤A.indicator w i+B.indicator w i := by
    by_cases a : i∈A <;> by_cases b : i∈B <;> simp [Set.indicator,a,b,wn]
  have h := (ws.indicator (A∪B)).tsum_le_tsum bound ((ws.indicator A).add (ws.indicator B))
  simp only [odds,_root_.tsum_subtype,←add_div]
  rw [(ws.indicator A).tsum_add (ws.indicator B)] at h
  exact div_le_div_of_nonneg_right h (tsum_nonneg wn)

theorem mixture {ι α : Type*} [Fintype ι] (w : ι×α→ℝ) (ws : Summable w)
    (wp : 0<∑'p,w p) (row : ∀t,0<∑'i,w (t,i)) (A : Set (ι×α)) {E : ℝ}
    (each : ∀t,odds (fun i => w (t,i)) {i | (t,i)∈A}≤E) : odds w A≤E := by
  have sum_eq (f : ι×α→ℝ) (hf : Summable f) :
      (∑' p, f p) = ∑ t : ι, ∑' i : α, f (t,i) :=
    hf.tsum_prod.trans (tsum_fintype _)
  have den : 0 < ∑ t : ι, ∑' i : α, w (t,i) := sum_eq w ws ▸ wp
  unfold odds
  rw [_root_.tsum_subtype,sum_eq (A.indicator w) (ws.indicator A),sum_eq w ws,
    div_le_iff₀ den,mul_sum]
  apply sum_le_sum;intro t _
  have h := (div_le_iff₀ (row t)).mp (each t)
  rw [_root_.tsum_subtype {i | (t,i)∈A} (fun i => w (t,i))] at h
  apply le_trans (le_of_eq ?_) h
  apply tsum_congr;intro i
  by_cases m : (t,i)∈A <;> simp [Set.indicator,m]

def outside (x : Axis) (R : ℝ) : Set ℤ := {i | R*x.width < |pos x.origin x.step i-x.center|}
def small (x : Axis) (L : ℝ) : Set ℤ := {i | |pos x.origin x.step i|≤L}

def left (A : Set ℤ) : Set (ℤ×ℤ) := {p | p.1∈A}
def right (A : Set ℤ) : Set (ℤ×ℤ) := {p | p.2∈A}

theorem eventMean {α : Type*} (w : α→ℝ) (A : Set α) :
    odds w A=mean w (fun i => if i∈A then 1 else 0) := by
  unfold odds mean;rw [_root_.tsum_subtype]
  congr 1;apply tsum_congr;intro i
  by_cases m : i∈A <;> simp [Set.indicator,m]

theorem oneAxis (x y : Axis) {ρ τ R L : ℝ} (tp : 0<τ) (rz : 0≤R) (lz : 0≤L)
    (ax : GaussianFibres.thetaError ((1*x.width)/x.step)≤1/2)
    (ay : GaussianFibres.thetaError ((τ*y.width)/y.step)≤1/2) :
    odds (joint x y ρ τ) (left (outside x R))≤32*tail R ∧
    odds (joint x y ρ τ) (left (small x L))≤8*(x.step+2*L)/x.width := by
  have h := axisBounds x y (ρ:=ρ) tp rz lz ax ay
  rw [eventMean,eventMean]
  have eq₁ (p : ℤ×ℤ) : (if p∈left (outside x R) then 1 else 0:ℝ)=(x.mesh 1 zero_lt_one ax).outside x.center R p.1 := by
    simp only [left,outside,Set.mem_setOf_eq,Mesh.outside,Mesh.central,Axis.mesh,one_mul,windowIff x.sp]
    split_ifs <;> first | rfl | exfalso;linarith
  have eq₂ (p : ℤ×ℤ) : (if p∈left (small x L) then 1 else 0:ℝ)=mask (x.mesh 1 zero_lt_one ax) L p.1 := by
    simp only [left,small,Set.mem_setOf_eq,mask,strip,Axis.mesh,windowIff x.sp,sub_zero,mul_one]
  simp_rw [eq₁,eq₂];exact h

theorem swapOdds (x y : Axis) {ρ τ : ℝ} (tp : 0<τ) (unit : ρ^2+τ^2=1) (A : Set ℤ) :
    odds (joint x y ρ τ) (right A)=odds (joint y x ρ τ) (left A) := by
  rw [eventMean,eventMean]
  exact swapProb x y tp unit (fun p => if p∈right A then (1:ℝ) else 0)

def bad (x y : Axis) (R L₁ L₂ : ℝ) : Set (ℤ×ℤ) :=
  (left (outside x R)∪right (outside y R)) ∪ (left (small x L₁)∪right (small y L₂))

theorem onGrid (x y : Axis) {ρ τ R L₁ L₂ : ℝ} (tp : 0<τ) (unit : ρ^2+τ^2=1)
    (rz : 0≤R) (l1 : 0≤L₁) (l2 : 0≤L₂)
    (ax : GaussianFibres.thetaError ((1*x.width)/x.step)≤1/2)
    (ay : GaussianFibres.thetaError ((τ*y.width)/y.step)≤1/2)
    (bx : GaussianFibres.thetaError ((τ*x.width)/x.step)≤1/2)
    (by₀ : GaussianFibres.thetaError ((1*y.width)/y.step)≤1/2) :
    odds (joint x y ρ τ) (bad x y R L₁ L₂)≤64*tail R+8*(x.step+2*L₁)/x.width+8*(y.step+2*L₂)/y.width := by
  let w := joint x y ρ τ
  have ws : Summable w := by
    change Summable (fun p => joint x y ρ τ p);simp_rw [factor x y tp ax ay];exact gridSummable _ _ _ _
  have union := unionBound w ws (fun _ => (Real.exp_pos _).le)
  obtain ⟨t₁,s₁⟩ := oneAxis x y (ρ:=ρ) tp rz l1 ax ay
  obtain ⟨t₂,s₂⟩ := oneAxis y x (ρ:=ρ) tp rz l2 by₀ bx
  rw [←swapOdds x y tp unit] at t₂ s₂
  have h := (union (left (outside x R)∪right (outside y R)) (left (small x L₁)∪right (small y L₂))).trans
    (add_le_add (union _ _) (union _ _))
  apply h.trans
  exact (add_le_add (add_le_add t₁ t₂) (add_le_add s₁ s₂)).trans_eq (by ring)

end PhysicalGaussianTails
#print axioms PhysicalGaussianTails.onGrid
#print axioms PhysicalGaussianTails.mixture
