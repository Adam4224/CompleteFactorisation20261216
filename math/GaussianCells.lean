module

public import SignedPhases
public import EvaluationPlane

@[expose] public section

/-! Astra 6.2. Oscillation of the Gaussian of the actual evaluation plane,
and the signed expectation after weighting the arithmetic rectangle. -/
noncomputable section
namespace GaussianCells
open Finset FiniteExpectation Real
open scoped BigOperators Classical

def Q (ρ τ u v : ℝ) := u^2+(v-ρ*u)^2/τ^2
def weight (ρ τ u v : ℝ) := Real.exp (-Real.pi*Q ρ τ u v)

theorem squareDiff (x y : ℝ) : |x^2-y^2|≤|x-y| * (|x|+|y|) := by
  rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)

theorem oscillation (ρ τ u v x y R δ : ℝ) (pr : |ρ|≤1) (tp : 0<τ) (t1 : τ≤1)
    (hu : |u|≤R) (hv : |v|≤R) (hx : |x|≤R) (hy : |y|≤R)
    (dx : |u-x|≤δ) (dy : |v-y|≤δ) :
    |Q ρ τ u v-Q ρ τ x y|≤10*R*δ/τ^2 := by
  have rz := (abs_nonneg _).trans hu
  have dz := (abs_nonneg _).trans dx
  have coord (a b : ℝ) (ra : |a|≤R) (rb : |b|≤R) : |b-ρ*a|≤2*R := by
    have t := abs_sub b (ρ*a)
    rw [abs_mul] at t
    have m := (mul_le_mul pr ra (abs_nonneg _) zero_le_one).trans_eq (one_mul R)
    linarith only [rb,t,m]
  have distance : |(v-ρ*u)-(y-ρ*x)|≤2*δ := by
    rw [show (v-ρ*u)-(y-ρ*x)=(v-y)-ρ*(u-x) by ring]
    have t := abs_sub (v-y) (ρ*(u-x))
    rw [abs_mul] at t
    have m := (mul_le_mul pr dx (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
    linarith only [dy,t,m]
  have one : |u^2-x^2|≤δ*(2*R) := (squareDiff u x).trans
    (mul_le_mul dx (by linarith only [hu,hx]) (add_nonneg (abs_nonneg _) (abs_nonneg _)) dz)
  have two : |(v-ρ*u)^2-(y-ρ*x)^2| ≤ (2*δ)*(4*R) := (squareDiff _ _).trans
    (mul_le_mul distance (by linarith only [coord u v hu hv,coord x y hx hy])
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith only [dz]))
  have ts := sq_pos_of_pos tp
  have ts1 : τ^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ tp.le t1 2
  have dBound := mul_le_mul_of_nonneg_left ts1 (mul_nonneg dz (mul_nonneg (by norm_num : (0:ℝ)≤2) rz))
  have decomp : Q ρ τ u v-Q ρ τ x y=(u^2-x^2)+((v-ρ*u)^2-(y-ρ*x)^2)/τ^2 := by unfold Q;ring
  rw [decomp]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos ts]
  apply (add_le_add one (div_le_div_of_nonneg_right two ts.le)).trans
  apply (le_div_iff₀ ts).mpr
  rw [add_mul,div_mul_cancel₀ _ ts.ne']
  linarith only [dBound]

theorem weightClose {ρ τ u v x y D : ℝ} (bd : |Q ρ τ u v-Q ρ τ x y|≤D)
    (small : Real.pi*D≤1) : |weight ρ τ u v/weight ρ τ x y-1|≤2*(Real.pi*D) := by
  let s := -Real.pi*(Q ρ τ u v-Q ρ τ x y)
  have b : |s|≤Real.pi*D := by
    dsimp only [s];rw [abs_mul,abs_neg,abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left bd Real.pi_pos.le
  have w : weight ρ τ u v/weight ρ τ x y=Real.exp s := by
    unfold weight;rw [←Real.exp_sub];congr 1;dsimp only [s];ring
  rw [w]
  exact (Real.abs_exp_sub_one_le (b.trans small)).trans (mul_le_mul_of_nonneg_left b (by norm_num))

theorem tiltedMean {Ω : Type*} (p : Law Ω) (f g : Ω→ℝ) {g₀ ε A H : ℝ} (gp : 0<g₀)
    (ez : 0≤ε) (small : ε<1) (signed : |p.mean f|≤A) (unsigned : p.mean (fun i => |f i|)≤H)
    (close : ∀i∈p.support,|g i/g₀-1|≤ε) :
    |p.mean (fun i => g i*f i)/p.mean g|≤(A+ε*H)/(1-ε) := by
  let h := fun i => g i/g₀
  have low : 1-ε≤p.mean h := (p.mean_const _).symm.le.trans (p.mono (fun i hi => by
    change 1-ε≤g i/g₀;linarith only [(abs_le.mp (close i hi)).1]))
  have norm := sub_pos.mpr small
  have hp := norm.trans_le low
  have split (i) : h i*f i=f i+(h i-1)*f i := by ring
  have err := (p.abs_mean (fun i => (h i-1)*f i)).trans (p.mono (g := fun i => ε*|f i|) (fun i hi => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (close i hi) (abs_nonneg _)))
  rw [p.mean_scale] at err
  have numerator : |p.mean (fun i => h i*f i)|≤A+ε*H := by
    simp only [split,p.mean_add]
    exact (abs_add_le _ _).trans (add_le_add signed (err.trans (mul_le_mul_of_nonneg_left unsigned ez)))
  have gId (i) : g i=g₀*h i := by dsimp only [h];field_simp [gp.ne']
  have nId : p.mean (fun i => g i*f i)=g₀*p.mean (fun i => h i*f i) := by
    rw [←p.mean_scale];apply p.congr;intro i _;rw [←mul_assoc,←gId]
  have dId : p.mean g=g₀*p.mean h := by rw [←p.mean_scale];exact p.congr (fun i _ => gId i)
  rw [nId,dId,mul_div_mul_left _ _ gp.ne',abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right numerator hp.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans numerator) norm low)

def cell (J : Finset ℕ) (X Y : ℕ→Finset ℕ) := J.sigma (fun j => X j ×ˢ Y j)
abbrev Point := Sigma (fun _ : ℕ => ℕ×ℕ)

theorem cardCell (J : Finset ℕ) (X Y : ℕ→Finset ℕ) :
    ((cell J X Y).card:ℝ)=∑j∈J,((X j).card:ℝ)*((Y j).card:ℝ) := by
  simp only [cell,card_sigma,card_product,Nat.cast_sum,Nat.cast_mul]

theorem actualSum (J : Finset ℕ) (X Y : ℕ→Finset ℕ) (f g : ℕ→ℝ) :
    (∑z∈cell J X Y,f z.2.1*g z.2.2)=∑j∈J,SignedPhases.rectangular (X j) (Y j) f g := by
  rw [cell,sum_sigma];rfl

def equalWeight (S : Finset Point) (ne : S.Nonempty) : Law Point :=
  Law.normalized S (fun _ => 1) (fun _ _ => zero_le_one) (by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using (Nat.cast_pos.mpr (card_pos.mpr ne) : (0:ℝ)<S.card))

theorem cellMean (J : Finset ℕ) (X Y : ℕ→Finset ℕ) (ne : (cell J X Y).Nonempty) (f g : ℕ→ℝ) :
    (equalWeight _ ne).mean (fun z => f z.2.1*g z.2.2) =
    (∑j∈J,SignedPhases.rectangular (X j) (Y j) f g)/(∑j∈J,((X j).card:ℝ)*((Y j).card:ℝ)) := by
  rw [←cardCell,←actualSum]
  exact Law.uniform_tape _ ne _

theorem absProduct (J : Finset ℕ) (X Y : ℕ→Finset ℕ) (ne : (cell J X Y).Nonempty)
    (f g : ℕ→ℝ) {M N : ℝ} (mz : 0≤M)
    (left : ∀j∈J,PhasePooling.average (X j) (fun i => |f i|)≤M)
    (right : ∀j∈J,PhasePooling.average (Y j) (fun i => |g i|)≤N) :
    (equalWeight _ ne).mean (fun z => |f z.2.1*g z.2.2|)≤M*N := by
  simp only [abs_mul]
  rw [cellMean J X Y ne (fun i => |f i|) (fun i => |g i|),←cardCell]
  apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr ne : 0<((cell J X Y).card:ℝ))).mpr
  rw [cardCell,mul_comm (M*N),sum_mul]
  apply sum_le_sum;intro j hj
  rw [SignedPhases.rectangularAverage]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have yz : 0≤PhasePooling.average (Y j) (fun i => |g i|) := by unfold PhasePooling.average;positivity
  exact mul_le_mul (left j hj) (right j hj) yz mz

structure Side where
  start : ℕ
  length : ℕ
  step : ℕ
  phase : ℕ→ℕ
  positive : 0<step
  wide : 2*step≤length
  sign : ℝ
  center : ℝ
  width : ℝ
  width_pos : 0<width

def Side.points (s : Side) (j : ℕ) :=
  ProgressionSieve.progression s.start s.length s.step (s.phase j)
def Side.coordinate (s : Side) (n : ℕ) := (s.sign*(n:ℝ)-s.center)/s.width

theorem Side.inhabited (s : Side) (j : ℕ) : (s.points j).Nonempty := by
  have h := (SignedPhases.cardinality s.start s.length s.step (s.phase j) s.positive s.wide).1
  have l : 0<(s.length:ℝ) := by exact_mod_cast (show 0<s.length by have := s.wide;have := s.positive;omega)
  have sp : 0<(s.step:ℝ) := by exact_mod_cast s.positive
  exact card_pos.mp (by exact_mod_cast ((half_pos (div_pos l sp)).trans_le h))

theorem cellInhabited (k : ℕ) (kp : 0<k) (l r : Side) :
    (cell (range k) l.points r.points).Nonempty := by
  obtain ⟨x,hx⟩ := l.inhabited 0
  obtain ⟨y,hy⟩ := r.inhabited 0
  exact ⟨⟨0,(x,y)⟩,mem_sigma.mpr ⟨mem_range.mpr kp,mem_product.mpr ⟨hx,hy⟩⟩⟩

/-- The finite law on the union of the tagged Cartesian progressions has
the actual plane weight. Single-coordinate phase discrepancies and
content energies enter separately. -/
theorem signedGaussianCell (a h K k : ℕ) (kp : 0<K) (jp : 0<k) (divides : K∣k)
    (hk : h.Coprime K) (l r : Side) (f g A B : ℕ→ℝ) (u v M N L₁ L₂ : ℝ)
    (ρ τ R δ x₀ y₀ : ℝ) (pr : |ρ|≤1) (tp : 0<τ) (t1 : τ≤1)
    (bx : |x₀|≤R) (by₀ : |y₀|≤R) (Lz : 0≤L₁) :
    let t := SignedPhases.key a h K
    let p := equalWeight _ (cellInhabited k jp l r)
    let G := fun z : Point => weight ρ τ (l.coordinate z.2.1) (r.coordinate z.2.2)
    let C := 10*R*δ/τ^2
    let ε := 2*(Real.pi*C)
    let V := 9*(Real.sqrt ((∑t∈K.divisors,((K/t).totient:ℝ)*(A t)^2)/K)*
       Real.sqrt ((∑t∈K.divisors,((K/t).totient:ℝ)*(B t)^2)/K)+u*N+M*v+u*v)
    ε<1 →
    (∀j∈range k,|PhasePooling.average (l.points j) f-A (t j)|≤u ∧ |A (t j)|≤M) →
    (∀j∈range k,|PhasePooling.average (r.points j) g-B (t j)|≤v ∧ |B (t j)|≤N) →
    (∀j∈range k,PhasePooling.average (l.points j) (fun i => |f i|)≤L₁) →
    (∀j∈range k,PhasePooling.average (r.points j) (fun i => |g i|)≤L₂) →
    (∀j∈range k,∀n∈l.points j,|l.coordinate n|≤R ∧ |l.coordinate n-x₀|≤δ) →
    (∀j∈range k,∀n∈r.points j,|r.coordinate n|≤R ∧ |r.coordinate n-y₀|≤δ) →
    |p.mean (fun z => G z*(f z.2.1*g z.2.2))/p.mean G|≤(V+ε*(L₁*L₂))/(1-ε) := by
  intro t p G C ε V small left right lm rm lc rc
  let F := fun z : Point => f z.2.1*g z.2.2
  have signed : |p.mean F|≤V := by
    rw [show p.mean F=_ from cellMean _ _ _ (cellInhabited k jp l r) f g]
    exact SignedPhases.signedCell a h K k kp jp divides hk l.start l.length l.step r.start r.length r.step
      l.positive r.positive l.wide r.wide l.phase r.phase f g A B u v M N left right
  have unsigned : p.mean (fun z => |F z|)≤L₁*L₂ := absProduct _ _ _ (cellInhabited k jp l r) f g Lz lm rm
  have close (z) (hz : z∈p.support) : |Q ρ τ (l.coordinate z.2.1) (r.coordinate z.2.2)-Q ρ τ x₀ y₀|≤C := by
    have mem := mem_sigma.mp hz
    obtain ⟨lh,rh⟩ := mem_product.mp mem.2
    obtain ⟨lb,ld⟩ := lc z.1 mem.1 z.2.1 lh
    obtain ⟨rb,rd⟩ := rc z.1 mem.1 z.2.2 rh
    exact oscillation _ _ _ _ _ _ _ _ pr tp t1 lb rb bx by₀ ld rd
  obtain ⟨z,hz⟩ := cellInhabited k jp l r
  have cz := (abs_nonneg _).trans (close z hz)
  have ez : 0≤ε := mul_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le cz)
  have limit : Real.pi*C≤1 := by change 2*(Real.pi*C)<1 at small;linarith only [small]
  apply tiltedMean p F G (g₀ := weight ρ τ x₀ y₀) (Real.exp_pos _) ez small signed unsigned
  exact fun z hz => weightClose (close z hz) limit

end GaussianCells
#print axioms GaussianCells.oscillation
#print axioms GaussianCells.weightClose
#print axioms GaussianCells.tiltedMean
#print axioms GaussianCells.absProduct
#print axioms GaussianCells.signedGaussianCell
