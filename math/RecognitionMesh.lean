module

public import RecognitionStripError

@[expose] public section

/-! Astra 6.2. Integer mesh cutoffs and the loss at the floors and ceilings
for both the centred interval and the shifted Hasse intervals. -/
noncomputable section
namespace RecognitionMesh
open Real RoundedPrimePhases
open scoped Classical

def M (V : ℝ) (vp : 0<V) : ℕ+ :=
  ⟨⌈(8*V)*Real.exp (4*V)⌉₊,Nat.ceil_pos.mpr (by positivity)⟩
def radiusBins (δ r : ℝ) := ⌊r/(2*δ)⌋₊
def low (L b : ℝ) := ⌈L*Real.exp (2*b/5)/(2*Real.pi)⌉₊
def high (L V : ℝ) := ⌊L*Real.exp (2*V)/(2*Real.pi)⌋₊
def oneBin (L : ℝ) := ⌊L/(2*Real.pi)⌋₊
def freq (L : ℝ) (n : ℕ) := 2*Real.pi*(n:ℝ)/L

theorem strideBound {V : ℝ} (vp : 0<V) :
    0<stride (M V vp) (8*V) ∧ stride (M V vp) (8*V)≤Real.exp (-4*V) := by
  let L := 8*V
  have lp : 0<L := by dsimp [L];positivity
  have c := Nat.le_ceil (L*Real.exp (4*V))
  change L*Real.exp (4*V)≤((M V vp:ℕ):ℝ) at c
  have p : 0<((M V vp:ℕ):ℝ) := Nat.cast_pos.mpr (M V vp).pos
  refine ⟨div_pos lp p,(div_le_iff₀ p).mpr ?_⟩
  have b := mul_le_mul_of_nonneg_left c (Real.exp_pos (-4*V)).le
  rw [show Real.exp (-4*V)*(L*Real.exp (4*V))=L*(Real.exp (-4*V)*Real.exp (4*V)) by ring,
    ←Real.exp_add,show -4*V+4*V=0 by ring,Real.exp_zero,mul_one] at b
  exact b

theorem bins {L r : ℝ} (M₀ : ℕ+) (lp : 0<L) (rp : 0<r) (small : r≤L)
    (fine : 4*stride M₀ L≤r) :
    let δ := stride M₀ L
    let m := radiusBins δ r
    0<m ∧ m≤M₀ ∧ r/(4*L)≤(m:ℝ)/(M₀:ℕ) ∧ (m:ℝ)*δ≤r/2 := by
  intro δ m
  have mpos : 0<((M₀:ℕ):ℝ) := Nat.cast_pos.mpr M₀.pos
  have dz : 0<δ := div_pos lp mpos
  have id : ((M₀:ℕ):ℝ)*δ=L := by dsimp [δ,stride];field_simp
  have f₀ := Nat.floor_le (div_nonneg rp.le (by linarith : 0≤2*δ))
  have f₁ := Nat.lt_floor_add_one (r/(2*δ))
  change (m:ℝ)≤r/(2*δ) at f₀
  change r/(2*δ)<(m:ℝ)+1 at f₁
  have two : 2≤r/(2*δ) := (le_div_iff₀ (by positivity)).mpr (by linarith only [fine])
  have lower : r/(2*δ)/2≤(m:ℝ) := by linarith only [f₁,two]
  have area := (le_div_iff₀ (by positivity : 0<2*δ)).mp f₀
  have size : (m:ℝ)*δ≤r/2 := by linarith only [area]
  have am : 0<(m:ℝ) := by linarith only [two,lower]
  have mm : (m:ℝ)≤(M₀:ℕ) := le_of_mul_le_mul_right (by rw [id];linarith only [rp,small,size]) dz
  refine ⟨Nat.cast_pos.mp am,Nat.cast_le.mp mm,?_,size⟩
  rw [div_le_div_iff₀ (by positivity : 0<4*L) mpos,←id]
  have half := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp lower
  have wt := (div_le_iff₀ (by positivity : 0<2*δ)).mp half
  nlinarith only [mul_le_mul_of_nonneg_right wt mpos.le]

theorem frequencies {L V b : ℝ} (lp : 4*Real.pi≤L) (bz : 0≤b)
    (sep : 2*Real.exp (2*b/5)≤Real.exp (2*V)) :
    let l := low L b
    let u := high L V
    let t := oneBin L
    0<t ∧ 0<l ∧ l≤u ∧ freq L l≥Real.exp (2*b/5) ∧ freq L u≤Real.exp (2*V) ∧
    ((2*l+1:ℕ):ℝ)≤4*L*Real.exp (2*b/5) ∧ L*Real.exp (2*V)/(4*Real.pi)≤(u:ℝ) ∧
    L/(4*Real.pi)≤(t:ℝ) ∧ 2*Real.pi*(t:ℝ)≤L := by
  intro l u t
  have pp := Real.pi_pos
  have pi1 := Real.pi_gt_three
  have Lp : 0<L := by linarith only [lp,pp]
  let v := Real.exp (2*b/5)
  let X := Real.exp (2*V)
  have v₁ : 1≤v := Real.one_le_exp (by linarith only [bz])
  have vpos : 0<v := zero_lt_one.trans_le v₁
  let z₁ := L*v/(2*Real.pi)
  let z₂ := L*X/(2*Real.pi)
  let z₀ := L/(2*Real.pi)
  have z0 : 2≤z₀ := (le_div_iff₀ (by positivity)).mpr (by linarith only [lp])
  have low : z₀≤z₁ := div_le_div_of_nonneg_right (le_mul_of_one_le_right Lp.le v₁) (by positivity)
  have d : 2*z₁≤z₂ := by
    dsimp only [z₁,z₂]
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left sep Lp.le]
  have high0 : 2≤z₂ := by linarith only [z0,low,d]
  have ll : z₁≤(l:ℝ) := Nat.le_ceil _
  have lu : (l:ℝ)<z₁+1 := Nat.ceil_lt_add_one (by linarith only [z0,low])
  have uu : (u:ℝ)≤z₂ := Nat.floor_le (by linarith only [high0])
  have ul : z₂<(u:ℝ)+1 := Nat.lt_floor_add_one _
  have tt : (t:ℝ)≤z₀ := Nat.floor_le (by linarith only [z0])
  have tl : z₀<(t:ℝ)+1 := Nat.lt_floor_add_one _
  have luN : (l:ℝ)≤(u:ℝ) := by linarith only [z0,low,lu,d,ul]
  have l₁ := (div_le_iff₀ (by positivity : 0<2*Real.pi)).mp ll
  have u₂ := (le_div_iff₀ (by positivity : 0<2*Real.pi)).mp uu
  have t₂ := (le_div_iff₀ (by positivity : 0<2*Real.pi)).mp tt
  have z₁small : z₁≤L*v := div_le_self (mul_nonneg Lp.le vpos.le) (by linarith only [pi1])
  refine ⟨Nat.cast_pos.mp (by linarith only [z0,tl] : 0<(t:ℝ)),
    Nat.cast_pos.mp (by linarith only [z0,low,ll] : 0<(l:ℝ)),Nat.cast_le.mp luN,
    (le_div_iff₀ Lp).mpr (by linarith only [l₁]),(div_le_iff₀ Lp).mpr (by linarith only [u₂]),?_,?_,?_,?_⟩
  · push_cast
    change 2*(l:ℝ)+1≤4*L*v
    nlinarith only [lu,z₁small,z0,low]
  · change L*X/(4*Real.pi)≤(u:ℝ)
    rw [show L*X/(4*Real.pi)=z₂/2 by dsimp only [z₂];ring]
    linarith only [ul,high0]
  · rw [show L/(4*Real.pi)=z₀/2 by dsimp only [z₀];ring];linarith only [tl,z0]
  · linarith only [t₂]

end RecognitionMesh
#print axioms RecognitionMesh.bins
#print axioms RecognitionMesh.frequencies
