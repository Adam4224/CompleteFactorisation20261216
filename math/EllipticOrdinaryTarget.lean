module

public import EllipticClassNumberGRH

@[expose] public section

/-! Astra 6.2. Only ordinary central orders enter the geometric elliptic
input. The actual raw triple population pays for deleting trace zero. -/

noncomputable section
namespace EllipticOrdinaryTarget
open Real Finset FastEllipticPublished FastEllipticTargetOnly
open EllipticTraceExceptions EllipticClassNumberTarget EllipticClassNumberGRH
open scoped Classical BigOperators
set_option maxHeartbeats 3900000

def ordinaryTrace (p m : ℕ) : Prop := ¬(p:ℤ)∣trace p m

theorem ordinary_of_nonzero {p m : ℕ} (pr : p.Prime) (mid : centred p m)
    (t0 : m≠p+1) : ordinaryTrace p m := by
  have nz : trace p m≠0 := by
    intro t
    apply t0
    change (p:ℤ)+1-m=0 at t
    omega
  have s := traceSquare mid
  have pp : (1:ℝ)<p := by exact_mod_cast pr.one_lt
  have lim : (p:ℝ)≤(p:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr pp.le) (show 0≤(p:ℝ) by positivity)]
  have sh : |(trace p m:ℝ)|<(p:ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [sq_abs]; exact s.trans_le lim)
  intro d
  have nd : p∣(trace p m).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr d
  have low := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) nd
  have rr : (p:ℝ)≤|(trace p m:ℝ)| := by
    have l : (p:ℝ)≤((trace p m).natAbs:ℝ) := by exact_mod_cast low
    rwa [Nat.cast_natAbs,Int.cast_abs] at l
  exact (not_le_of_gt sh) rr

/-- The weighted curve mass is required only at prime-to-characteristic
traces. Twists at the opposite trace are in separate order fibres. -/
def OrdinaryDeuring : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],3<p → ∀ m : ℕ,centred p m → ordinaryTrace p m →
    classMass p m=(EllipticReducedKronecker.H (discriminant p m):ℝ)

theorem orderLower (grh : CharacterAbel.GRH) (deuring : OrdinaryDeuring) (formula : WeightedFormula)
    (p : ℕ) [Fact p.Prime] (p3 : 3<p) {m : ℕ} (mid : centred p m) (ord : ordinaryTrace p m) :
    tripleConstant*(p:ℝ)^2*sqrt (p:ℝ)/log (p:ℝ)≤(Nat.card (ModelOrders p {m}):ℝ) := by
  have prime : p.Prime := Fact.out
  have p5 : 5≤p := by
    have no : p≠4 := fun e=>(by decide : ¬Nat.Prime 4) (e ▸ prime)
    omega
  let z := 4*p+1
  have z1 : 1<z := by dsimp [z]; omega
  have lz : 0<log (z:ℝ) := log_pos (Nat.one_lt_cast.mpr z1)
  have logLe : log (z:ℝ)≤2*log (p:ℝ) := logDiscriminantLimit p5
  obtain ⟨lo,hi,magnitude⟩ := discrRange prime.pos mid
  have lb : classConstant*sqrt (-(discriminant p m:ℝ))/log (z:ℝ)≤classMass p m :=
    (everyDiscriminant grh formula z1 lo hi (discrModFour p m)).trans_eq
      (deuring p p3 m mid ord).symm
  have price : classConstant/2*sqrt (p:ℝ)/log (p:ℝ)≤classMass p m := calc
    _ = classConstant*sqrt (p:ℝ)/(2*log (p:ℝ)) := by ring
    _ ≤ classConstant*sqrt (p:ℝ)/log (z:ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg classConstant_pos.le (sqrt_nonneg _)) lz logLe
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt magnitude) classConstant_pos.le) lz.le).trans lb
  calc
    _ = ((p:ℝ)^2/4)*(classConstant/2*sqrt (p:ℝ)/log (p:ℝ)) := by dsimp [tripleConstant]; ring
    _ ≤ ((p:ℝ)^2/4)*classMass p m := mul_le_mul_of_nonneg_left price (by positivity)
    _ ≤ _ := rawOrderLower p m p3 mid

/-- The single deletion gives one more order of slack than required by the
implemented target predicate. The printed interval and tape are unchanged. -/
theorem strongTarget (grh : CharacterAbel.GRH) (deuring : OrdinaryDeuring) (formula : WeightedFormula)
    (p : ℕ) [Fact p.Prime] (p3 : 3<p) (S : Finset ℕ) (central : ∀m∈S,centred p m) :
    tripleConstant*((S.card:ℝ)-1)*(p:ℝ)^2*sqrt (p:ℝ)/log (p:ℝ) ≤
      (Nat.card (ModelOrders p S):ℝ) := by
  let G := S.erase (p+1)
  have hc : S.card≤G.card+1 := by
    by_cases mem : p+1∈S
    · have e : G.card+1=S.card := card_erase_add_one mem
      omega
    · rw [show G=S from erase_eq_of_notMem mem]
      omega
  have hr : (S.card:ℝ)≤(G.card:ℝ)+1 := by exact_mod_cast hc
  let price := tripleConstant*(p:ℝ)^2*sqrt (p:ℝ)/log (p:ℝ)
  have lp : 0<log (p:ℝ) := log_pos (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  have t0 : 0<tripleConstant := tripleConstant_pos
  have price0 : 0≤price := by dsimp [price]; positivity
  have each (m : ℕ) (hm : m∈G) : price≤(Nat.card (ModelOrders p {m}):ℝ) :=
    orderLower grh deuring formula p p3 (central m (mem_erase.mp hm).2)
      (ordinary_of_nonzero Fact.out (central m (mem_erase.mp hm).2) (mem_erase.mp hm).1)
  calc
    _ = ((S.card:ℝ)-1)*price := by dsimp [price]; ring
    _ ≤ (G.card:ℝ)*price := mul_le_mul_of_nonneg_right (by linarith only [hr]) price0
    _ = ∑_m∈G,price := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑m∈G,(Nat.card (ModelOrders p {m}):ℝ) := sum_le_sum each
    _ ≤ ∑m∈S,(Nat.card (ModelOrders p {m}):ℝ) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _=>by positivity)
    _ = _ := by rw [rawOrderSum,Nat.cast_sum]

theorem target (grh : CharacterAbel.GRH) (deuring : OrdinaryDeuring) (formula : WeightedFormula) :
    TargetTriples tripleConstant := by
  intro p _ p3 S central
  have t0 : 0<tripleConstant := tripleConstant_pos
  have lp : 0<log (p:ℝ) := log_pos (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  refine le_trans ?_ (strongTarget grh deuring formula p p3 S central)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : (S.card:ℝ)-2≤(S.card:ℝ)-1) t0.le)
      (sq_nonneg _)) (sqrt_nonneg _)) lp.le

end EllipticOrdinaryTarget

#print axioms EllipticOrdinaryTarget.ordinary_of_nonzero
#print axioms EllipticOrdinaryTarget.strongTarget
#print axioms EllipticOrdinaryTarget.target
