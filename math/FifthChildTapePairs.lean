module

public import FifthChildPairAtSearch

@[expose] public section

/-! Astra 6.2. Positive and signed products on the original bounded tape. -/
noncomputable section
namespace FifthChildTapePairs
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open FifthChildPointCase FifthChildPairAtSearch
open FifthSourcePairCase (fixed)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem transferPrice {N : ℕ} (j64 : 64≤N.size) (hl : H N≤N.size)
    (r1 : 1≤ShortDescent.rate N) (rl : ShortDescent.rate N≤N.size) {x y : ℝ}
    (dx : exp (-(2048*H N))≤x) (dy : exp (-(2048*H N))≤y) :
    2*exp (-((N.size:ℝ)^9))≤x*y*exp (-(77*ShortDescent.rate N)) ∧
    x*y*exp (-(77*ShortDescent.rate N))+2*exp (-((N.size:ℝ)^9))≤
      x*y*exp (-(76*ShortDescent.rate N)) := by
  let R := ShortDescent.rate N
  let j := (N.size:ℝ)
  have x0 := (exp_pos _).le.trans dx
  have y0 := (exp_pos _).le.trans dy
  have jL : 64≤j := by dsimp only [j]; exact_mod_cast j64
  have large : 1+4096*H N+77*R≤j^9 := by
    have sq := mul_le_mul_of_nonneg_right jL (show 0≤j by linarith only [jL])
    have cu := mul_le_mul_of_nonneg_right sq (show 0≤j by linarith only [jL])
    have cl := mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ)≤64)
    have eq : j^3=j*j*j := by ring
    have cube : 4096*j≤j^3 := by linarith only [eq,cu,cl]
    have quad : 262144*j≤j^4 := by
      have mul := mul_le_mul_of_nonneg_right cube (show 0≤j by linarith only [jL])
      have sqm := mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ)≤4096)
      nlinarith only [mul,sqm]
    apply (show 1+4096*H N+77*R≤j^4 by dsimp only [j,R] at *; linarith only [quad,hl,rl,jL]).trans
    exact pow_le_pow_right₀ (by linarith only [jL]) (by decide)
  have e1 : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp 1]
  have budget : 2*exp (-(j^9))≤x*y*exp (-(77*R)) := calc
    _ ≤ exp 1*exp (-(j^9)) := mul_le_mul_of_nonneg_right e1 (exp_pos _).le
    _ ≤ exp (-(2048*H N))*exp (-(2048*H N))*exp (-(77*R)) := by
      rw [←exp_add,←exp_add,←exp_add]
      apply exp_le_exp.mpr
      linarith only [large]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul dx dy (exp_pos _).le x0) (exp_pos _).le
  refine ⟨budget,?_⟩
  have spare : (2:ℝ)≤exp R := by
    exact e1.trans (exp_le_exp.mpr r1)
  calc
    _ ≤ x*y*exp (-(77*R))+x*y*exp (-(77*R)) := add_le_add_right budget _
    _ = x*y*(2*exp (-(77*R))) := by ring
    _ ≤ x*y*(exp R*exp (-(77*R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right spare (exp_pos _).le) (mul_nonneg x0 y0)
    _ = _ := by rw [←exp_add,show R+ -(77*R)= -(76*R) by ring]

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀(n q y Q r : ℕ) [Fact q.Prime] (c e : ℕ→ℤ),n+2=mainDegree N →
    let M := ShortScorePhysicalWidth.fieldM N
    let V := childV N
    2<q → V<q → q≤childY N → V≤3*M/4 → Q∈fieldPrimes M → r∈offsets M →
    (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀ j,0≤e j ∧ e j≤1) →
    let f := fixed n Q r c e
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀ (s : ZMod q),admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈childBox q y M V Q r s → w∈childBox q y M V Q r s → v≠w →
    let mean := FifthChildRootLaw.conditionalMean N n Q r q f s
    let A := radius N q Q r v
    let B := radius N q Q r w
    let x := FifthChildRadial.ρ N ⌊A⌋₊
    let y' := FifthChildRadial.ρ N ⌊B⌋₊
    let o := ScalarPopulations.ordinary (cutoff N)
    let u := FifthChildSignedPair.residual N (FifthSourceUnit.step Q r v).natAbs A C
    let t := FifthChildSignedPair.residual N (FifthSourceUnit.step Q r w).natAbs B C
    |mean (fun c => o (value q Q r f v c)*o (value q Q r f w c))|≤2*(N.size:ℝ)^30760*x*y' ∧
    (1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      |mean (fun c => u (value q Q r f v c)*t (value q Q r f w c))|≤x*y'*exp (-(76*ShortDescent.rate N))) := by
  filter_upwards [FifthChildPairAtSearch.ideal rh grh C Cp,FifthChildSignedLaw.signed,FifthChildRootLaw.conditional,
    FifthChildSignedPair.anchorFloor rh,FifthOwnSeparated.coefficientPrices,FifthChildRationalPopulation.childExponent] with N ideal tape positive floors sizes ex
  intro n q y Q r fact c e deg M V q2 qv qY VM hQ hr rough anchor digits bits f fan bin mon fd s hs v w hv hw ne mean A B x y' o u t
  with_reducible
    have estimates := ideal n q y Q r c e deg q2 qv qY VM hQ hr rough anchor digits bits fan bin mon fd s hs v w hv hw ne
  have floor {i : ℕ×ℕ} (hi : i∈childBox q y M V Q r s) : exp (-(2048*H N))≤FifthChildRadial.ρ N ⌊radius N q Q r i⌋₊ := by
    have iv : PointData q y M V Q r s i := by with_reducible exact @FifthChildAlgebra.pointData q y M V Q r s hQ hr i hi
    obtain ⟨b,s0,s1⟩ := strip iv
    have upper : q≤2*V^2 := by
      have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (iv.below.trans_le (denominatorLe iv.denominator)))
      have qp : 0<(q:ℝ) := Nat.cast_pos.mpr fact.out.pos
      have l := log_le_log qp (Nat.cast_le.mpr qY)
      have square : (q:ℝ)≤(V:ℝ)^2 := (log_le_log_iff qp (pow_pos vp 2)).mp (by
        rw [log_pow];have wide := ex.2.2.1;change log (childY N:ℝ)/2≤log (V:ℝ) at wide
        norm_num only [Nat.cast_ofNat];linarith only [l,wide])
      have sq : q≤V^2 := by exact_mod_cast square
      omega
    exact floors q _ i.2 1 _ fact.out.pos (Int.natAbs_pos.mpr (stepPositive iv).ne') zero_lt_one
      qY b (denominatorLe iv.denominator) (by simpa only [mul_one] using upper) s0 (s1.trans (by norm_num)) (stepBound iv)
  with_reducible
    obtain ⟨noise,add⟩ := transferPrice sizes.1 sizes.2.2.2.1 sizes.2.2.2.2.1 sizes.2.2.2.2.2 (@floor v hv) (@floor w hw)
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let raw := FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (ShortScorePhysicalWidth.sigma N:ℝ)) id E
  let p := fun c => o (value q Q r f v c)*o (value q Q r f w c)
  let b := fun c => u (value q Q r f v c)*t (value q Q r f w c)
  have oBounds (l) : 0≤o l ∧ o l≤1 := by
    change 0≤ScalarPopulations.ordinary (cutoff N) l ∧ ScalarPopulations.ordinary (cutoff N) l≤1
    unfold ScalarPopulations.ordinary
    split <;> norm_num
  have z := (positive n Q r q deg q2 qY f s hs).2 p (fun c =>
    ⟨mul_nonneg (oBounds _).1 (oBounds _).1,(mul_le_mul (oBounds _).2 (oBounds _).2 (oBounds _).1 zero_le_one).trans_eq (one_mul 1)⟩)
  have close (l) := FifthChildSignedPair.rangeUnit N (FifthSourceUnit.step Q r v).natAbs A C l
  have close' (l) := FifthChildSignedPair.rangeUnit N (FifthSourceUnit.step Q r w).natAbs B C l
  have near := tape n Q r q deg q2 qY f s hs b (fun c => by
    rw [show b c=u _*t _ from rfl,abs_mul];exact (mul_le_mul (close _) (close' _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have R := sizes.2.2.2.2.1
  have cf := exp_le_one_iff.mpr (by linarith only [R] : -(77*ShortDescent.rate N)≤0)
  have xz : 0≤x := by with_reducible exact (exp_pos _).le.trans (@floor v hv)
  have yz : 0≤y' := by with_reducible exact (exp_pos _).le.trans (@floor w hw)
  have mulz : 0≤x*y' := mul_nonneg xz yz
  have j1 : 1≤(N.size:ℝ) := by exact_mod_cast (show 1≤N.size by omega)
  have p1 := one_le_pow₀ (n := 30760) j1
  change |mean p-raw p|≤_ at z
  change |mean b-raw b|≤_ at near
  change |raw p|≤(N.size:ℝ)^30760*x*y' ∧ (_ → |raw b|≤x*y'*exp (-(77*ShortDescent.rate N))) at estimates
  constructor
  · have epay := (le_mul_of_one_le_left mulz p1)
    have ec : exp (-((N.size:ℝ)^9))≤x*y' := (by linarith only [(exp_pos (-((N.size:ℝ)^9))).le,noise] :
      exp (-((N.size:ℝ)^9))≤x*y'*exp (-(77*ShortDescent.rate N))).trans (mul_le_of_le_one_right mulz cf)
    have bound := abs_sub_le (mean p) (raw p) 0
    simp only [sub_zero] at bound
    change |mean p|≤_
    linarith only [bound,z,estimates.1,ec,epay,show (N.size:ℝ)^30760*(x*y')=(N.size:ℝ)^30760*x*y' by ring,
      show 2*(N.size:ℝ)^30760*x*y'=2*((N.size:ℝ)^30760*x*y') by ring]
  · intro gap
    have bound := abs_sub_le (mean b) (raw b) 0
    simp only [sub_zero] at bound
    change |mean b|≤_
    linarith only [bound,near,estimates.2 gap,add]
end FifthChildTapePairs
#print axioms FifthChildTapePairs.actual
