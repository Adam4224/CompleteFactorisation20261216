module

public import IntegratedGridResidual
public import EvaluationPlane

@[expose] public section

/-! Astra 6.2. Ordered pairs at the actual evaluation-plane angle in
the sampled rational box, grouped by the two literal floor indices. -/
noncomputable section
namespace ActualThinPairs
open Real Finset RootGridPairs GridPointCounts EvaluationPlane FiniteExpectation
open scoped BigOperators Classical

abbrev Point := ℤ×ℤ
def slope (p : Point) := (p.1:ℝ)/(p.2:ℝ)
def height (r Q : ℝ) (p : Point) := r*(p.2:ℝ)-Q*(p.1:ℝ)
def x (J : ℕ) (V : ℝ) (p : Point) := (J:ℝ)*(p.2:ℝ)/V
def y (J : ℕ) (r Q M V : ℝ) (p : Point) := (J:ℝ)*height r Q p/(M*V)
def key (J : ℕ) (r Q M V : ℝ) (p : Point) : Cell := (⌊x J V p⌋₊,⌊y J r Q M V p⌋₊)
def angle (n : ℕ) (p q : Point) := (sine (row (n+2) (slope p)) (row (n+2) (slope q)))⁻¹
def thin (P : Finset Point) (n J : ℕ) (p : Point) := P.filter (fun q => 16*(J:ℝ)<angle n p q)

structure Bounds (r Q M V : ℝ) (p : Point) : Prop where
  lo : V/2≤(p.2:ℝ)
  hi : (p.2:ℝ)≤3*V/4
  low : M*V/16≤height r Q p
  high : height r Q p≤M*V/8
  slopeBound : |slope p|≤11/12

theorem coordinates {J : ℕ} (jp : 0<J) {r Q M V : ℝ} (mp : 0<M) (vp : 0<V)
    {p : Point} (box : Bounds r Q M V p) :
    (J:ℝ)/2≤x J V p ∧ x J V p≤3*(J:ℝ)/4 ∧ 0≤y J r Q M V p ∧ y J r Q M V p≤(J:ℝ)/8 := by
  have jr := (Nat.cast_pos.mpr jp : (0:ℝ)<J)
  have mv := mul_pos mp vp
  have lo := mul_le_mul_of_nonneg_left box.lo jr.le
  have hi := mul_le_mul_of_nonneg_left box.hi jr.le
  have high := mul_le_mul_of_nonneg_left box.high jr.le
  exact ⟨(le_div_iff₀ vp).mpr (by linarith only [lo]),(div_le_iff₀ vp).mpr (by linarith only [hi]),
    div_nonneg (mul_nonneg jr.le ((by linarith only [mv] : 0≤M*V/16).trans box.low)) mv.le,
    (div_le_iff₀ mv).mpr (by nlinarith only [high])⟩

theorem position {J : ℕ} (jp : 0<J) {r Q M V : ℝ} (mp : 0<M) (vp : 0<V)
    {p : Point} (box : Bounds r Q M V p) :
    key J r Q M V p∈grid J ∧ ∃z : Position J,inCell z (key J r Q M V p) ∧ z.b=x J V p ∧ z.z=y J r Q M V p := by
  have jr := (Nat.cast_pos.mpr jp : (0:ℝ)<J)
  obtain ⟨xl,xh,yl,yh⟩ := coordinates jp mp vp box
  have xp : 0≤x J V p := by linarith only [xl,jr]
  let u := x J V p;let v := y J r Q M V p
  have ux : ⌊u⌋₊<J := (Nat.floor_lt xp).mpr (by linarith only [xh,jr])
  have vy : ⌊v⌋₊<J := (Nat.floor_lt yl).mpr (by linarith only [yh,jr])
  refine ⟨mem_product.mpr ⟨mem_range.mpr ux,mem_range.mpr vy⟩,
    ⟨u,v,xl,by linarith only [xh,jr],yl,by linarith only [yh,xl]⟩,?_,rfl,rfl⟩
  exact ⟨Nat.floor_le xp,(Nat.lt_floor_add_one _).le,Nat.floor_le yl,(Nat.lt_floor_add_one _).le⟩

theorem determinantAtAngle {n J : ℕ} (jp : 0<J) {r Q M V : ℝ} (vp : 0<V)
    {p q : Point} (b : Bounds r Q M V p) (c : Bounds r Q M V q) (edge : 16*(J:ℝ)<angle n p q) :
    |(p.1:ℝ)*(q.2:ℝ)-(q.1:ℝ)*(p.2:ℝ)|≤V^2/J := by
  have jr : (0:ℝ)<J := Nat.cast_pos.mpr jp
  have bp : 0<(p.2:ℝ) := by linarith only [b.lo,vp]
  have cp : 0<(q.2:ℝ) := by linarith only [c.lo,vp]
  let h := |(p.1:ℝ)*(q.2:ℝ)-(q.1:ℝ)*(p.2:ℝ)|
  have df : |slope p-slope q|=h/((p.2:ℝ)*(q.2:ℝ)) := by
    rw [show slope p-slope q=((p.1:ℝ)*(q.2:ℝ)-(q.1:ℝ)*(p.2:ℝ))/((p.2:ℝ)*(q.2:ℝ)) by dsimp only [slope];field_simp <;> ring]
    rw [abs_div,abs_of_pos (mul_pos bp cp)]
  by_cases eq : slope p=slope q
  · rw [eq,sub_self,abs_zero,eq_comm,div_eq_zero_iff] at df
    have hz := df.resolve_right (mul_pos bp cp).ne'
    change h≤_;rw [hz];exact div_nonneg (sq_nonneg V) jr.le
  have estimate := edge.trans_le (reciprocalSine n b.slopeBound c.slopeBound eq)
  rw [abs_sub_comm,df] at estimate
  have hp : 0<h := by
    have pos : 0< |slope p-slope q| := abs_pos.mpr (sub_ne_zero.mpr eq)
    rw [df] at pos;exact (div_pos_iff_of_pos_right (mul_pos bp cp)).mp pos
  have price := (lt_div_iff₀ (div_pos hp (mul_pos bp cp))).mp estimate
  rw [←mul_div_assoc] at price
  have spent := (div_lt_iff₀ (mul_pos bp cp)).mp price
  have bv : (p.2:ℝ)≤V := by linarith only [b.hi,vp]
  have cv : (q.2:ℝ)≤V := by linarith only [c.hi,vp]
  have size := mul_le_mul bv cv cp.le vp.le
  change h≤V^2/J
  apply (le_div_iff₀ jr).mpr;nlinarith only [spent,size,mul_nonneg jr.le hp.le]

theorem contained {P : Finset Point} {n J : ℕ} (jp : 0<J) {r Q M V : ℝ}
    (mp : 0<M) (vp : 0<V) (qz : 0≤Q) (qm : Q≤M)
    (box : ∀p∈P,Bounds r Q M V p) {p q : Point} (ph : p∈P) (qh : q∈P) (edge : q∈thin P n J p) :
    near J (key J r Q M V p) (key J r Q M V q) := by
  obtain ⟨i,ia,ib,iz⟩ := (position jp mp vp (box p ph)).2
  obtain ⟨k,ka,kb,kz⟩ := (position jp mp vp (box q qh)).2
  refine ⟨i,k,ia,ka,?_⟩
  rw [ib,iz,kb,kz]
  exact GridPointCounts.determinant _ _ _ _ r Q M V J mp vp (Nat.cast_pos.mpr jp) qz qm
    (determinantAtAngle jp vp (box p ph) (box q qh) (mem_filter.mp edge).2)

theorem count {P : Finset Point} {n J : ℕ} (jp : 0<J) {r Q M V : ℝ}
    (mp : 0<M) (vp : 0<V) (qz : 0≤Q) (qm : Q≤M) (box : ∀p∈P,Bounds r Q M V p) :
    (StrongConcentration.thinCount P (thin P n J):ℝ)≤
      ((13*J:ℕ):ℝ)*∑i∈grid J,(population P (key J r Q M V) i)^2 :=
  GridPointCounts.thin P J jp _ (fun p ph => (position jp mp vp (box p ph)).1) _
    (fun _ ph _ qh edge => contained jp mp vp qz qm box ph qh edge)

end ActualThinPairs
#print axioms ActualThinPairs.count
