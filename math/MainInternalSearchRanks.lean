module

public import MainInternalSearchPopulation
public import MainActualRecursiveTree

@[expose] public section

/-! Astra 6.2. The rank space and rational population at an actual non-carried
internal label. Denominators may be on either side of the parent prime. -/
noncomputable section
namespace MainInternalSearchRanks
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational FifthChildRationalPopulation
open FifthOwnRationalPopulation (mesh)
open MainActualRecursiveMass MainActualRecursiveTree MainActualDescentDepth OriginalMainLocalCount
open scoped Classical BigOperators Topology
set_option maxRecDepth 13000
set_option maxHeartbeats 2000000

theorem subset {q y M V Q r : ℕ} (pr : q.Prime) (s : ZMod q) :
    childBox q y M V Q r s⊆rawBox q M V Q r s := by
  intro v hv
  obtain ⟨pair,ht,lo,hi,_,cop,sl⟩ := mem_filter.mp hv
  have bmem := (mem_filter.mp (mem_product.mp pair).2).1
  have unit : ¬q∣v.2 := by
    intro dv
    have b0 := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    have a0 : (v.1:ZMod q)=0 := by rw [sl,b0,mul_zero]
    have da := (ZMod.natCast_eq_zero_iff _ _).mp a0
    exact pr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd da dv)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp pair).1,bmem⟩,ht,lo,hi,sl,unit⟩

theorem rank {q y M V Q r : ℕ} (pr : q.Prime) (s : ZMod q) (present : (childBox q y M V Q r s).Nonempty)
    (volume : 1≤(V:ℝ)^2/q) : (rankSpace (rawBox q M V Q r s).card:ℝ)≤6*((V:ℝ)^2/q) := by
  let T := rawBox q M V Q r s
  obtain ⟨v,hv⟩ := present
  have p : v.1.Coprime v.2 := (mem_filter.mp hv).2.2.2.2.2.1
  have vt : v∈T := subset pr s hv
  have card := determinantCard pr.pos s T (fun w hw => by
    obtain ⟨pair,_,_,_,sl,_⟩ := mem_filter.mp hw
    obtain ⟨a,b⟩ := mem_product.mp pair
    exact ⟨(mem_range.mp a).le,(mem_Ioc.mp b).1,(mem_Ioc.mp b).2.trans (by omega),sl⟩) vt p
  have pad : (rankSpace T.card:ℝ)≤((2*T.card:ℕ):ℝ) := Nat.cast_le.mpr (rankSpaceBounds (card_pos.mpr ⟨v,vt⟩)).2
  have c : (T.card:ℝ)≤((2*(V^2/q)+1:ℕ):ℝ) := Nat.cast_le.mpr card
  have fl : ((V^2/q:ℕ):ℝ)≤(V:ℝ)^2/q := by rw [←Nat.cast_pow];exact Nat.cast_div_le
  push_cast at pad c
  change (rankSpace T.card:ℝ)≤_
  linarith only [pad,c,fl,volume]

theorem actual (rh : RiemannHypothesis) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(n e q h : ℕ) (A : BaseFamily N n) [Fact q.Prime],
      baseBits N≤e → e≤firstBits N → 2^baseBits N≤q → q≤2^e → 2^step N e<q →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
      ∀xs,¬failedTree A (h+1) e q Q r s xs →
      let m := childReference q (y N) (M N) (internalWidth N e)
      let R := childBox q (y N) (M N) (internalWidth N e) Q r s
      let T := rawBox q (M N) (internalWidth N e) Q r s
      m/2≤R.card ∧ (R.card:ℝ)≤exp (η*H N)*m ∧ R⊆T ∧
        (rankSpace T.card:ℝ)≤6*((internalWidth N e:ℝ)^2/q) := by
  filter_upwards [MainInternalRational.referenceFloor rh,boxExcess,
      OriginalWeightedExcess.meshPrices 0 0 (η/2) le_rfl le_rfl (half_pos ηp),
      FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (2*log 2/η),
      FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1] with N lower volume prices later hbig
  intro n e q h A inst lo hi qlo qhi live Q hQ r hr s adm xs good m R T
  have pr := inst.out
  have direct : ¬MainMarkedGridException.bad N e q Q r s := by
    intro exc
    apply good
    simp only [failedTree,extend,if_neg (not_le.mpr live),dif_pos pr]
    exact Or.inl (Or.inr (Or.inl exc))
  have ok : ¬deficient q (y N) (M N) (internalWidth N e) Q r s := fun x=>direct (Or.inl x)
  have pop : m/2≤R.card := by
    rw [←childBoxCount hQ hr s adm]
    exact le_of_not_gt (fun z=>ok ⟨adm,z⟩)
  have m1 : 1≤m := (Real.one_le_exp (by linarith only [hbig] : 0≤(97/100:ℝ)*H N)).trans
    (lower e q lo hi pr qlo qhi)
  have positive : 0<(R.card:ℝ) := lt_of_lt_of_le (by linarith only [m1]) pop
  have bare := MainInternalSearchPopulation.actual hQ hr s direct prices.1 (zero_le_one.trans m1)
  have p : (mesh N:ℝ)*exp (-(η/2)*H N)≤1 := by simpa using! prices.2.2
  have canc := mul_le_mul_of_nonneg_right p (exp_pos ((η/2)*H N)).le
  rw [mul_assoc,←exp_add,show -(η/2)*H N+(η/2)*H N=0 by ring,exp_zero,mul_one,one_mul] at canc
  have two : 2≤exp ((η/2)*H N) := by
    apply (exp_log (by norm_num : (0:ℝ)<2)).symm.le.trans
    apply exp_le_exp.mpr
    have z := (div_le_iff₀ ηp).mp later
    nlinarith only [z]
  have price := mul_le_mul canc two (by norm_num : (0:ℝ)≤2) (exp_pos _).le
  rw [←exp_add,show η/2*H N+η/2*H N=η*H N by ring] at price
  have u := mul_le_mul_of_nonneg_left (by linarith only [m1] : m+1≤2*m) (Nat.cast_nonneg (mesh N) : (0:ℝ)≤mesh N)
  have l := volume e q pr.pos qhi
  have Vp : 0<(internalWidth N e:ℝ) := by unfold internalWidth FifthHighBoxes.width;positivity
  have vol : 1≤(internalWidth N e:ℝ)^2/q := by
    rw [←log_nonneg_iff (div_pos (sq_pos_of_pos Vp) (Nat.cast_pos.mpr pr.pos)),log_div (pow_ne_zero _ Vp.ne') (Nat.cast_pos.mpr pr.pos).ne',log_pow]
    norm_num only [Nat.cast_ofNat] at *
    linarith only [l,hbig]
  exact ⟨pop,bare.trans (u.trans ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right price (zero_le_one.trans m1)))),subset pr s,
    rank pr s (card_pos.mp (Nat.cast_pos.mp positive)) vol⟩

end MainInternalSearchRanks
#print axioms MainInternalSearchRanks.actual
