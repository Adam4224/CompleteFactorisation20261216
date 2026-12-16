module

public import FifthCleanOctaves

@[expose] public section

/-! Astra 6.2. The anchored centered family realizes the deterministic base
selected by the printed field sampler on each actual rational draw. -/
noncomputable section
namespace CenteredFieldUniqueness
open Filter Finset FifthBaseCenter FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization FifthSourcePairCase
open scoped Classical BigOperators Topology
set_option maxRecDepth 4500
set_option maxHeartbeats 800000

private theorem digitStep (c : ℕ→ℤ) (d : ℕ) (r Q : ℤ) :
    homogeneous c (d+1) r Q=homogeneous c d r Q*Q+c (d+1)*r^(d+1) := by
  unfold homogeneous
  rw [sum_range_succ,Nat.sub_self,pow_zero,mul_one,sum_mul]
  apply congrArg (fun z => z+c (d+1)*r^(d+1))
  apply sum_congr rfl
  intro j hj
  have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show d+1-j=(d-j)+1 by omega,pow_succ]
  ring

private theorem digitUnique {Q : ℕ} {a b : ℤ} (odd : Odd Q)
    (ha : |(a:ℝ)|≤(Q:ℝ)/2) (hb : |(b:ℝ)|≤(Q:ℝ)/2)
    (eq : (a:ZMod Q)=(b:ZMod Q)) : a=b := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  have ll (z : ℤ) (l : -((Q:ℝ)/2)≤z) : -(Q:ℤ)≤2*z := by exact_mod_cast (by linarith only [l] : -(Q:ℝ)≤2*(z:ℝ))
  have uu (z : ℤ) (u : (z:ℝ)≤(Q:ℝ)/2) : 2*z≤(Q:ℤ) := by exact_mod_cast (by linarith only [u] : 2*(z:ℝ)≤(Q:ℝ))
  have small : |a-b|<(Q:ℤ) := abs_lt.mpr (by
    have := ll a al
    have := uu a au
    have := ll b bl
    have := uu b bu
    constructor <;> omega)
  have zero : ((a-b:ℤ):ZMod Q)=0 := by push_cast;exact sub_eq_zero.mpr eq
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero) small)

theorem digits {Q r : ℕ} [Fact Q.Prime] (odd : Odd Q) (rp : 0<r) (rq : r<Q)
    (d : ℕ) (a b : ℕ→ℤ) (anchor : homogeneous a d (r:ℤ) Q=homogeneous b d (r:ℤ) Q)
    (ba : ∀j,0<j → j≤d → |(a j:ℝ)|≤(Q:ℝ)/2)
    (bb : ∀j,0<j → j≤d → |(b j:ℝ)|≤(Q:ℝ)/2) : ∀j,j≤d → a j=b j := by
  induction d with
  | zero =>
    intro j hj
    have eq := Nat.eq_zero_of_le_zero hj
    simpa [eq,homogeneous] using anchor
  | succ d ih =>
    rw [digitStep,digitStep] at anchor
    have z := congrArg (fun w : ℤ => (w:ZMod Q)) anchor
    push_cast at z
    simp only [ZMod.natCast_self,mul_zero,zero_add] at z
    have r0 : (r:ZMod Q)≠0 := fun h => Nat.not_dvd_of_pos_of_lt rp rq ((ZMod.natCast_eq_zero_iff r Q).mp h)
    have e := digitUnique odd (ba _ (Nat.succ_pos _) le_rfl) (bb _ (Nat.succ_pos _) le_rfl)
      (mul_right_cancel₀ (pow_ne_zero (d+1) r0) z)
    rw [e] at anchor
    have q0 : (Q:ℤ)≠0 := by exact_mod_cast (Fact.out : Q.Prime).ne_zero
    have same := mul_right_cancel₀ q0 (add_right_cancel anchor)
    intro j hj
    by_cases top : j=d+1
    · exact top ▸ e
    · exact ih same (fun i hi hd => ba i hi hd.step) (fun i hi hd => bb i hi hd.step) j (by omega)

private theorem anchorError (Q r d : ℕ) (c e : ℕ→ℤ) :
    homogeneous (corrected Q r c e) d (r:ℤ) Q=homogeneous c d (r:ℤ) Q-(r:ℤ)^(d+1)*e d := by
  induction d with
  | zero => simp [homogeneous,corrected]
  | succ d ih =>
    rw [digitStep,digitStep,ih]
    simp only [corrected,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [pow_succ (r:ℤ) (d+1)]
    ring

private theorem coeff {d : ℕ} (f : FieldIncidences.Form d) (j : Fin (d+1)) :
    (baseForm 2 f).coeff j=(f j:ZMod 2) := by
  simp only [baseForm,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro i _ ne
    have h : (i:ℕ)≠j := fun a => ne (Fin.ext a)
    simp [h,Ne.symm h]
  · simp

theorem form {N n Q r : ℕ} [Fact Q.Prime] (odd : Odd Q) (rp : 0<r) (rq : r<Q)
    (a b e t : ℕ→ℤ)
    (an : homogeneous a (n+2) (r:ℤ) Q=N) (bn : homogeneous b (n+2) (r:ℤ) Q=N)
    (ba : ∀j,0<j → j≤n+2 → |(a j:ℝ)|≤(Q:ℝ)/2)
    (bb : ∀j,0<j → j≤n+2 → |(b j:ℝ)|≤(Q:ℝ)/2)
    (be : ∀j,0≤e j ∧ e j≤1) (bt : ∀j,0≤t j ∧ t j≤1)
    (ae : FieldIncidences.evaluation (fixed n Q r a e) (r,Q)=N)
    (at' : FieldIncidences.evaluation (fixed n Q r b t) (r,Q)=N)
    (binary : baseForm 2 (fixed n Q r a e)=baseForm 2 (fixed n Q r b t)) :
    fixed n Q r a e=fixed n Q r b t := by
  let d := n+2
  have eq := digits odd rp rq d a b (an.trans bn.symm) ba bb
  have er : (r:ℤ)^(d+1)≠0 := pow_ne_zero _ (by exact_mod_cast rp.ne')
  have endBit (c E : ℕ→ℤ) (h : homogeneous c d (r:ℤ) Q=N)
      (anchor : FieldIncidences.evaluation (fixed n Q r c E) (r,Q)=N) : E d=0 := by
    rw [evaluate] at anchor
    change homogeneous (corrected Q r c E) d (r:ℤ) Q=N at anchor
    rw [anchorError,h] at anchor
    exact (mul_eq_zero.mp (by linarith only [anchor] : (r:ℤ)^(d+1)*E d=0)).resolve_left er
  have et : e d=t d := (endBit a e an ae).trans (endBit b t bn at').symm
  have bits : ∀j≤d,e j=t j := by
    intro j hj
    refine Nat.decreasingInduction (motive:=fun i _ => e i=t i) ?_ et hj
    intro i hi ih
    have bd : i+1≤d := hi
    let k : Fin (n+2+1) := ⟨i+1,by change i+1<d+1;omega⟩
    have v := congrArg (fun v : Polynomial (ZMod 2) => v.coeff k) binary
    change (baseForm 2 (fixed n Q r a e)).coeff k.val=(baseForm 2 (fixed n Q r b t)).coeff k.val at v
    rw [coeff _ k,coeff _ k] at v
    change ((corrected Q r a e (i+1):ℤ):ZMod 2)=((corrected Q r b t (i+1):ℤ):ZMod 2) at v
    simp only [corrected,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,eq _ bd,ih,Int.cast_sub,Int.cast_add,
      Int.cast_mul,Int.cast_natCast,ZMod.natCast_eq_one_iff_odd.mpr odd,one_mul] at v
    have m : (e i:ZMod 2)=(t i:ZMod 2) := add_left_cancel (sub_left_inj.mp v)
    obtain ⟨ea,eb⟩ := be i
    obtain ⟨ta,tb⟩ := bt i
    have ee : e i=0 ∨ e i=1 := by omega
    have tt : t i=0 ∨ t i=1 := by omega
    rcases ee with ee|ee <;> rcases tt with tt|tt <;> simp [ee,tt] at m ⊢
  funext j
  have jd : j.val≤d := by have := j.isLt;change j.val<d+1 at this;omega
  dsimp only [fixed,corrected]
  rw [eq j jd,bits j jd,bits (j.val-1) ((Nat.sub_le _ _).trans jd)]

theorem baseAgreement {N n m Q r : ℕ} {F : Polynomial (ZMod 2)} (a b : BaseFamily N n m F)
    (m32 : 32≤m) (hQ : Q∈fieldPrimes m) (hr : r∈offsets m) :
    a.form Q r=b.form Q r := by
  obtain ⟨prime,low,_⟩ := fieldPrimeData hQ
  letI : Fact Q.Prime := ⟨prime⟩
  have q2 : 2<Q := by omega
  have odd := prime.odd_of_ne_two q2.ne'
  have rp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
  obtain ⟨an,ba,be,ae,af⟩ := a.valid Q hQ r hr
  obtain ⟨bn,bb,bt,at',bf⟩ := b.valid Q hQ r hr
  exact form odd rp (offsetLt hQ hr) _ _ _ _ an bn ba bb be bt ae at' (af.trans bf.symm)

open FifthSourceIncidence FifthCleanOctaves FifthOwnRationalPopulation

private theorem scarceLocal {N n Q r : ℕ} (C : ℝ) (a b : ℕ→ℕ→FieldIncidences.Form (n+2))
    (h : a Q r=b Q r) (xs : List (Option ℤ)) :
    scarce C N n Q r a xs=scarce C N n Q r b xs := by
  have c (i : Children N) (s : ZMod (childPrime i)) :
      childBad C N n a i Q r s xs=childBad C N n b i Q r s xs := by
    cases i with
    | inl q => simp only [childBad,FifthIncomingRough.bad,FifthIncomingDebit.failure,FifthIncomingRough.childOutside,h]
    | inr q => rfl
  have lost (p : ℕ) : lostPoints childPrime (childBad C N n a) N n p Q r (a Q r) xs=
      lostPoints childPrime (childBad C N n b) N n p Q r (b Q r) xs := by
    ext v
    simp only [lostPoints,mem_filter,h,c]
  have fr (P : ℕ) : fraction C N n P Q r a xs=fraction C N n P Q r b xs := by
    unfold fraction
    apply congrArg (fun S : Finset ℕ => (S.card:ℝ)/(sourcePrimes P).card)
    ext p
    have agreement : fails C N n p Q r a xs ↔ fails C N n p Q r b xs := by
      unfold fails cleanCount
      rw [lost p,h]
    simp only [mem_filter]
    exact and_congr Iff.rfl agreement
  simp only [scarce,fr]

/-- Pointwise validation for every implementation returning the anchored centered
digits and the prescribed binary form. The probability uses the original field sampler. -/
theorem printedField (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀base : BaseFamily N n (M N) F,
      (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀p,printedWindow N p →
        ¬actualBad N p Q r → SourceTest N n p Q r (base.form Q r)) ∧
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
        onField (originalSampler N large sp) N n (fun Q r xs => if scarce C N n Q r base.form xs then 1 else 0)≤
          Real.exp (-(25*ShortDescent.rate N)) := by
  obtain ⟨C,C0,law⟩ := simultaneous rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [law,FifthIncomingPooledBudget.parentDenominatorLower rh] with N law den
  intro n degree rough F monic irr fd base
  obtain ⟨model,own,common⟩ := law n degree rough F monic irr fd
  have eq (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) :=
    baseAgreement base model den.1 hQ hr
  refine ⟨fun Q hQ r hr p hp good => (eq Q hQ r hr).symm ▸ own Q hQ r hr p hp good,?_⟩
  intro large sp
  apply le_trans _ (common large sp)
  apply originalMono
  intro Q hQ r hr
  have agree : (fun xs => if scarce C N n Q r base.form xs then (1:ℝ) else 0)=
      (fun xs => if scarce C N n Q r model.form xs then 1 else 0) := by
    funext xs
    rw [scarceLocal C base.form model.form (eq Q hQ r hr) xs]
  exact (congrArg (SamplerTransfer.vector (originalSampler N large sp).mean (n+2)) agree).le

end CenteredFieldUniqueness

#print axioms CenteredFieldUniqueness.form
#print axioms CenteredFieldUniqueness.printedField
