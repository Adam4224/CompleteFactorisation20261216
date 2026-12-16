module

public import AuxiliaryPointDensity

@[expose] public section

/-! Astra 6.2. Ordinary-RH numerator counts for the actual auxiliary
source or internal rational box, uniformly in its prescribed divisor. -/
noncomputable section
namespace AuxiliaryRationalNumerators
open Filter Real IntegerInputScales AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop floorExpLog tops nums numeratorFromRH)
open scoped Topology
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def upper (δ E : ℝ) (N : ℕ) := log (height δ N:ℝ)+log (alphabet δ E N:ℝ)
def lower (δ E K : ℝ) (N : ℕ) := upper δ E N-(log 8+K*H N+log 2)

theorem scales (δ E K : ℝ) (dp : 0<δ) (ep : 0<E) :
    Tendsto (fun N=>lower δ E K N/workScale N) atTop (𝓝 (1/δ)) ∧
    Tendsto (fun N=>upper δ E N/workScale N) atTop (𝓝 (1/δ)) := by
  have up := (heightScale δ dp).add (AuxiliaryCroppedDensity.cutoffWork δ E dp ep)
  rw [add_zero] at up
  have u : Tendsto (fun N=>upper δ E N/workScale N) atTop (𝓝 (1/δ)) :=
    up.congr (fun N=>by dsimp only [upper];ring)
  have z := ((workTop.inv_tendsto_atTop.const_mul (log 8)).add (timeFraction.const_mul K)).add
    (workTop.inv_tendsto_atTop.const_mul (log 2))
  have l := u.sub z
  simp only [mul_zero,add_zero,sub_zero] at l
  exact ⟨l.congr (fun N=>by simp only [lower,Pi.inv_apply];ring),u⟩

theorem endpoint (δ E K : ℝ) (dp : 0<δ) (ep : 0<E) :
    ∀ᶠ N : ℕ in atTop,∀p : ℕ,0<p → log (p:ℝ)≤K*H N →
    let z := tops (height δ N) (alphabet δ E N) p
    0<z ∧ lower δ E K N≤log (z:ℝ) ∧ log (z:ℝ)≤upper δ E N := by
  have lim := (scales δ E K dp ep).1
  have pos := one_div_pos.mpr dp
  filter_upwards [lim.eventually (lt_mem_nhds pos),(heightScale δ dp).eventually (lt_mem_nhds pos),
    workTop.eventually_gt_atTop 0] with N zpos mpos wp
  intro p pp ph z
  let m := height δ N
  let V := alphabet δ E N
  have m0 : 0<(m:ℝ) := by
    have l := (lt_div_iff₀ wp).mp mpos
    rw [zero_mul] at l
    change 0<log (m:ℝ) at l
    by_contra! no
    rw [le_antisymm no (Nat.cast_nonneg m),log_zero] at l
    exact lt_irrefl _ l
  have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  let X := (m:ℝ)*V/(8*p)
  have xp : 0<X := div_pos (mul_pos m0 v0) (mul_pos (by norm_num) p0)
  have id : log X=upper δ E N-(log 8+log (p:ℝ)) := by
    rw [show X=(m:ℝ)*V/(8*p) from rfl,log_div (mul_pos m0 v0).ne' (mul_pos (by norm_num) p0).ne',
      log_mul m0.ne' v0.ne',log_mul (by norm_num) p0.ne'];rfl
  have l0 := (lt_div_iff₀ wp).mp zpos
  rw [zero_mul] at l0
  change 0<upper δ E N-(log 8+K*H N+log 2) at l0
  have big : log 2≤log X := by linarith only [l0,id,ph]
  have floor := floorExpLog big
  rw [exp_log xp] at floor
  have eq : ⌊X⌋₊=z := by
    change ⌊(m:ℝ)*V/(8*p)⌋₊=m*V/(8*p)
    have z := Nat.floor_div_eq_div (K:=ℝ) (m*V) (8*p)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using z
  rw [eq] at floor
  refine ⟨floor.1,?_,?_⟩
  · dsimp only [lower];linarith only [floor.2.1,ph,id]
  · linarith only [floor.2.2,id,log_nonneg (Nat.one_le_cast.mpr pp),log_nonneg (by norm_num : (1:ℝ)≤8)]

theorem actual (rh : RiemannHypothesis) (δ E δa A δr R ε : ℝ)
    (dp : 0<δ) (ep : 0<E) (da : 0<δa) (aa : 0<A) (dr : 0<δr) (rp : 0<R) (slack : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀p : ℕ,0<p → p≤alphabet δr R N →
      let m := height δ N
      let V := alphabet δ E N
      let y := alphabet δa A N
      let z := tops m V p
      0<z ∧ (z:ℝ)*exp (-((1/δ/(3*A)+ε)*H N))/8≤(nums y m V p).card := by
  let lo := lower δ E (R+1)
  let hi := upper δ E
  let ex := bits δa A
  have bounds := scales δ E (R+1) dp ep
  have y := alphabetScale δa A da aa
  have a := one_div_pos.mpr dp
  obtain ⟨s,interval⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [endpoint δ E (R+1) dp ep,AuxiliaryPointDensity.cap δr R dr rp,
    AuxiliaryUniformDensity.density rh (1/δ) A ε a aa slack lo hi ex bounds.1 bounds.2 y,
    AuxiliaryUniformDensity.axes (1/δ) A ε s a aa slack lo hi ex bounds.1 bounds.2 y] with N box cap price axis
  intro p pp pmax m V ys z
  obtain ⟨zp,zl,zu⟩ := box p pp (cap p pp pmax)
  have pos : 0<(z:ℝ) := Nat.cast_pos.mpr zp
  obtain ⟨eb,thres,_,fy,uf,same⟩ := axis (z:ℝ) pos zl zu
  have s := (interval _ thres (ex N) m V p eb fy uf same).1
  have q := (le_div_iff₀ pos).mp (price (z:ℝ) pos zl zu)
  refine ⟨zp,?_⟩
  apply le_trans _ s
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ)≤8)
  simpa only [mul_comm] using q

end AuxiliaryRationalNumerators
#print axioms AuxiliaryRationalNumerators.actual
