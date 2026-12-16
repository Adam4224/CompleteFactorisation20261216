module

public import FastEllipticShortOrbits
public import FastEllipticPublished

@[expose] public section

/-! Astra 6.2. Lenstra's weighted class estimates imply the exact raw
triple bounds used by the finite factor-producing search. -/

noncomputable section

namespace FastEllipticWeightedSource
open FastEllipticShortOrbits FastEllipticModelFibres FastEllipticPublished
open scoped Classical BigOperators

variable {K : Type*} [Field K] [Finite K]

def weight {P : ℕ → Prop} (c : Classes K P) : ℝ :=
  1/(Nat.card (Auto c):ℝ)

theorem cardFibre (p : ℕ) [Fact p.Prime] {P : ℕ → Prop} (c : Classes (ZMod p) P) :
    (Nat.card (Fibre c):ℝ) = ((p:ℝ)-1)*weight c := by
  have h := congrArg (fun n : ℕ => (n:ℝ)) (orbitSize p c)
  push_cast [Nat.Prime.one_le (Fact.out : p.Prime)] at h
  letI : Nonempty (Auto c) := ⟨1⟩
  have apos : 0 < Nat.card (Auto c) := Nat.card_pos
  have nonzero : (Nat.card (Auto c):ℝ) ≠ 0 := by exact_mod_cast apos.ne'
  rw [weight,mul_one_div]
  exact (eq_div_iff nonzero).2 h

theorem tripleWeight (p : ℕ) [Fact p.Prime] (P : ℕ → Prop) :
    (Nat.card (Raw (ZMod p) P):ℝ) =
      ((p:ℝ)-1)*∑ c : Classes (ZMod p) P, weight c*((order c-1:ℕ):ℝ) := by
  rw [rawByOrbits,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Nat.cast_mul,cardFibre,mul_assoc]

theorem secondaryOrder {r n : ℕ} (hr : r.Prime) : n.Coprime r ↔ ¬r∣n :=
  Nat.coprime_comm.trans hr.coprime_iff_not_dvd

/-- Lenstra (1.9)(b) and (1.15), in his normalization (1.4).
Classes and reciprocal rational automorphism weights use the native
short-Weierstrass orbit and stabilizer. -/
structure WeightedClasses (cT cS : ℝ) : Prop where
  target : ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ S : Finset ℕ,
    (∀ m∈S, centred p m) →
    cT*((S.card:ℝ)-2)*Real.sqrt (p:ℝ)/Real.log (p:ℝ) ≤
      ∑ c : Classes (ZMod p) (fun n => n∈S), weight c
  secondary : ∀ (q : ℕ) [Fact q.Prime], 3<q → ∀ r : ℕ, r.Prime →
    cS*(q:ℝ) ≤ ∑ c : Classes (ZMod q) (fun n => n.Coprime r), weight c

/-- Only the lower half of Hasse is used. The affine count has no point
at infinity. -/
def HasseLower : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 3<q →
    ∀ c : Classes (ZMod q) (fun _ => True),
    (q:ℝ)-2*Real.sqrt (q:ℝ) ≤ ((order c-1:ℕ):ℝ)

private theorem changeClassPredicate {P : ℕ → Prop} {q : ℕ} [Fact q.Prime]
    (h : HasseLower) (q3 : 3<q) (c : Classes (ZMod q) P) :
    (q:ℝ)-2*Real.sqrt (q:ℝ) ≤ ((order c-1:ℕ):ℝ) := by
  let a : Coefficients (ZMod q) (fun _ => True) :=
    ⟨(representative c).1,(representative c).2.1,trivial⟩
  have e := orbitOrder (c:=classOf a) ⟨a,rfl⟩
  change order c = order (classOf a) at e
  rw [e]
  exact h q q3 (classOf a)

private theorem centredAffine {p m : ℕ} (p3 : 3<p) (hm : centred p m) :
    (p:ℝ)/2 ≤ ((m-1:ℕ):ℝ) := by
  have p4 : (4:ℝ)≤p := by exact_mod_cast (show 4≤p by omega)
  have sq := Real.sq_sqrt (show 0≤(p:ℝ) by positivity)
  have root := Real.sqrt_nonneg (p:ℝ)
  have affLe : (m:ℝ)-1≤((m-1:ℕ):ℝ) := by
    by_cases hm1 : 1≤m
    · rw [Nat.cast_sub hm1,Nat.cast_one]
    · have e : m=0 := by omega
      simp [e]
  have lower := hm.1
  nlinarith only [p4,sq,root,affLe,lower,
    mul_nonneg (show 0≤(p:ℝ)-4 by linarith) (show 0≤(p:ℝ) by positivity)]

private theorem hasseAffine {q : ℕ} [Fact q.Prime] (q3 : 3<q) {m : ℕ}
    (h : (q:ℝ)-2*Real.sqrt (q:ℝ) ≤ (m:ℝ)) : (q:ℝ)/5≤(m:ℝ) := by
  have qpos : 0≤(q:ℝ) := by positivity
  have sq := Real.sq_sqrt qpos
  have root := Real.sqrt_nonneg (q:ℝ)
  have qpr : q.Prime := Fact.out
  have qcase : q = 5 ∨ 7≤q := by
    by_cases h7 : 7≤q
    · exact Or.inr h7
    · left
      have n4 : ¬Nat.Prime 4 := by decide
      have n6 : ¬Nat.Prime 6 := by decide
      interval_cases q <;> first | rfl | contradiction
  rcases qcase with rfl | h7
  · have m0 : 0<m := by
      by_contra! bad
      have e : m=0 := by omega
      simp only [e,Nat.cast_zero] at h
      have rootLt : Real.sqrt (5:ℝ) < 5/2 :=
        (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
      norm_num at h
      linarith
    have one : (1:ℝ)≤m := by exact_mod_cast m0
    norm_num at one ⊢
    exact one
  · have q7 : (7:ℝ)≤q := by exact_mod_cast h7
    nlinarith only [sq,root,h,q7,
      mul_nonneg (show 0≤(q:ℝ)-7 by linarith) qpos]

private theorem sumComparison (p : ℕ) [Fact p.Prime] {P : ℕ → Prop} (p3 : 3<p) {b : ℝ}
    (b0 : 0≤b) (lower : ∀ c : Classes (ZMod p) P, b≤((order c-1:ℕ):ℝ)) :
    (p:ℝ)/2*b*(∑ c : Classes (ZMod p) P,weight c) ≤ (Nat.card (Raw (ZMod p) P):ℝ) := by
  have p2 : (p:ℝ)/2≤(p:ℝ)-1 := by
    have : (4:ℝ)≤p := by exact_mod_cast (show 4≤p by omega)
    linarith
  have h : (∑ c : Classes (ZMod p) P,weight c*b) ≤
      ∑ c : Classes (ZMod p) P,weight c*((order c-1:ℕ):ℝ) := by
    apply Finset.sum_le_sum
    intro c _
    exact mul_le_mul_of_nonneg_left (lower c) (by unfold weight; positivity)
  rw [tripleWeight, mul_assoc, mul_comm b, Finset.sum_mul]
  exact mul_le_mul p2 h (Finset.sum_nonneg (fun c _ => by unfold weight; positivity))
    (by
      have : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
      linarith)

theorem published {cT cS : ℝ} (t0 : 0<cT) (s0 : 0<cS)
    (source : WeightedClasses cT cS) (hasse : HasseLower) :
    0<min (cT/4) (cS/10) ∧ PublishedTriples (min (cT/4) (cS/10)) := by
  have c0 : 0<min (cT/4) (cS/10) := lt_min (by positivity) (by positivity)
  refine ⟨c0,⟨?_,?_⟩⟩
  · intro p _ p3 S hs
    have log0 : 0<Real.log (p:ℝ) := by
      apply Real.log_pos
      exact_mod_cast (Fact.out : p.Prime).one_lt
    have b : (p:ℝ)/2*(p/2)*(∑ c : Classes (ZMod p) (fun n => n∈S),weight c) ≤
        (Nat.card (ModelOrders p S):ℝ) :=
      sumComparison p p3 (by positivity) (fun c => centredAffine p3 (hs _ (representative c).2.2))
    by_cases small : S.card<2
    · have csmall : (S.card:ℝ)-2≤0 := by
        have : (S.card:ℝ)<2 := by exact_mod_cast small
        linarith
      have nonpos : min (cT/4) (cS/10)*((S.card:ℝ)-2)*(p:ℝ)^2*Real.sqrt (p:ℝ)/
          Real.log (p:ℝ) ≤ 0 := by
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos c0.le csmall)
              (by positivity)) (by positivity)) log0.le
      exact nonpos.trans (by positivity)
    have cs : 0≤(S.card:ℝ)-2 := by
      have e : (2:ℝ)≤S.card := by exact_mod_cast (le_of_not_gt small)
      linarith
    have bound := mul_le_mul_of_nonneg_left (source.target p p3 S hs)
      (show 0≤(p:ℝ)/2*(p/2) by positivity)
    apply le_trans _ (bound.trans b)
    calc _ ≤ (cT/4)*((S.card:ℝ)-2)*(p:ℝ)^2*Real.sqrt (p:ℝ)/Real.log (p:ℝ) := by
          gcongr
          exact min_le_left _ _
         _ = _ := by ring
  · intro q _ q3 r hr
    have b : (q:ℝ)/2*(q/5)*(∑ c : Classes (ZMod q) (fun n => n.Coprime r),weight c) ≤
        (Nat.card {t : GuardedEllipticTrial.Draw (ZMod q) //
          GuardedEllipticProbability.SecondGood r t}:ℝ) :=
      sumComparison q q3 (by positivity) (fun c => hasseAffine q3 (changeClassPredicate hasse q3 c))
    have bound := mul_le_mul_of_nonneg_left (source.secondary q q3 r hr)
      (show 0≤(q:ℝ)/2*(q/5) by positivity)
    apply le_trans _ (bound.trans b)
    calc _ ≤ (cS/10)*(q:ℝ)^3 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
         _ = _ := by ring

#print axioms tripleWeight
#print axioms published

end FastEllipticWeightedSource
