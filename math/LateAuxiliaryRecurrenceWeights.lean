module

public import LateAuxiliaryParentExchange

@[expose] public section

/-! Astra 6.2. Charge the whole same-field child debit by an actual
harmonic prime sum, including every complete routed parent octave. -/
noncomputable section
namespace LateAuxiliaryRecurrenceWeights
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryExecutionCounts (State)
open LateAuxiliaryExecutedTree (children Child childData)
open LateAuxiliaryParentExchange (inherited inheritedSource)
open LateAuxiliaryIncomingBudget (active c cp)
open LateAuxiliaryIncomingDebit (bandIncidence taggedIncidence price maskedRows)
open AuxiliaryChildDebit (childMass massNonneg)
open AuxiliaryCleanTape (tapeMean)
open AuxiliaryPrintedScales (alphabet)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 25000
local instance {j N : ℕ} {R : Row} (q : Child j R N) : Fact q.val.Prime := ⟨(childData q).1⟩

def mass {j N n : ℕ} (R : Row) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : State) :=
  ∑q : Child j R N,childMass (M:=fieldHeight j N) u f (bad q.val)/(q.val:ℝ)

theorem massNonnegative {j N n : ℕ} (R : Row) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : State) :
    0≤mass (j:=j) (N:=N) R u f bad :=
  sum_nonneg (fun q _=>div_nonneg (massNonneg u f (bad q.val)) (Nat.cast_nonneg q.val))

theorem harmonic {j N : ℕ} (R : Row) :
    (∑q : Child j R N,(1:ℝ)/(q.val:ℝ))≤1+log (childAt j R N:ℝ) := by
  have sub : children j R N⊆Icc 1 (childAt j R N) := by
    intro q h
    exact mem_Icc.mpr ⟨(mem_filter.mp h).2.pos,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  rw [show (univ : Finset (Child j R N))=(children j R N).attach from Finset.univ_eq_attach _]
  have b := (sum_attach (children j R N) (fun q : ℕ=>(1:ℝ)/(q:ℝ))).trans_le
    (sum_le_sum_of_subset_of_nonneg sub (fun q _ _=>one_div_nonneg.mpr (Nat.cast_nonneg q)))
  have e := harmonic_le_one_add_log (childAt j R N)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at e
  simp only [Rat.cast_inv,Rat.cast_natCast] at e
  exact b.trans (by simpa only [one_div] using e)

theorem reciprocalSchwarz {j N : ℕ} {R : Row} (x : Child j R N→ℝ) (h : ∀q,0≤x q) :
    (∑q : Child j R N,sqrt (x q)/(q.val:ℝ))≤
      sqrt (∑q : Child j R N,(1:ℝ)/(q.val:ℝ))*sqrt (∑q : Child j R N,x q/(q.val:ℝ)) := by
  let f := fun q : Child j R N => (1:ℝ)/(q.val:ℝ)
  let g := fun q : Child j R N => x q/(q.val:ℝ)
  have f0 (q) : 0≤f q := one_div_nonneg.mpr (Nat.cast_nonneg _)
  have g0 (q) : 0≤g q := div_nonneg (h q) (Nat.cast_nonneg _)
  have b := Real.sum_sqrt_mul_sqrt_le univ f0 g0
  apply le_trans _ b
  apply sum_le_sum
  intro q _
  have qp : 0<(q.val:ℝ) := Nat.cast_pos.mpr (childData q).1.pos
  rw [←sqrt_mul (f0 q)]
  dsimp only [f,g]
  rw [div_mul_div_comm,one_mul,←pow_two,sqrt_div (h q),sqrt_sq qp.le]

theorem caps {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,((active j R N).card:ℝ)≤(D N)^3 ∧
      1+log (childAt j R N:ℝ)≤(D N)^3 ∧ 1+log (parentAt j R N:ℝ)≤(D N)^3 := by
  have md : 0<mainD := by norm_num [mainD]
  filter_upwards [AuxiliaryPointDensity.cap mainD 2048 md (by norm_num),LateAuxiliaryWindow.scales late row,
    LateAuxiliaryExecutedSchedule.widths late,geometry,Dtop.eventually_ge_atTop 5000] with N cap scales shape geo Dlarge
  have dp := zero_lt_one.trans_le geo.1
  have a : (D N)^(1/3:ℝ)≤D N := (rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (1/3:ℝ)≤1)).trans_eq (rpow_one _)
  have Hcap : H N≤(D N)^2 := by
    unfold H
    rw [pow_two]
    exact mul_le_mul a geo.2.2.2.2 (zero_le_one.trans geo.2.1) dp.le
  have q0 : 0<childAt j R N := alphabetEq j R N ▸ Nat.pow_pos (by decide : 0<(2:ℕ))
  have zp (k : ℕ) : 0<(2:ℕ)^k := Nat.pow_pos (by decide)
  have ca := scales.2.2.2.2.1
  have tail := cap (childAt j R N) q0 ((shape R row).2.2.2.2.le.trans ca)
  have head := cap (parentAt j R N) (zp _) ca
  have mult := mul_le_mul_of_nonneg_right Dlarge (sq_nonneg (D N))
  have lg : (1/2:ℝ)≤log 2 := (show (1/2:ℝ)<0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
  have copy : (parentExp j R N:ℝ)≤4098*H N := by
    change log ((2^parentExp j R N:ℕ):ℝ)≤_ at head
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at head
    have h := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (parentExp j R N))
    linarith only [h,head]
  have sz : ((active j R N).card:ℝ)≤parentExp j R N := by
    apply Nat.cast_le.mpr
    simp only [active,Nat.card_Ico]
    exact Nat.sub_le _ _
  refine ⟨sz.trans (copy.trans (by nlinarith only [Hcap,mult,sq_nonneg (D N)])),?_,?_⟩
  all_goals have d2 : (1:ℝ)≤(D N)^2 := one_le_pow₀ (n := _) geo.1
  · nlinarith only [tail,Hcap,mult,d2]
  · exact (add_le_add_right (cap (parentAt j R N) (zp _) ca) _).trans (by nlinarith only [Hcap,mult,d2])

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=fieldDegree j N →
    (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (bad : State),
    let M:=fieldHeight j N
    let f:=base.form
    let u:=AuxiliaryActualRootLaw.sampler N large
    let T:=mass (j:=j) (N:=N) R u f bad
    (R.source=false → tapeMean u M (n+2) (inherited j N R (active j R N) f bad)≤(D N)^140*sqrt T) ∧
    (R.source=true → ∀p : ℕ,p.Prime → p≤parentAt j R N → N.Coprime p →
       tapeMean u M (n+2) (inheritedSource j N R p f bad)≤(D N)^140*sqrt T) := by
  filter_upwards [maskedRows rh grh late row,caps late row,geometry,Dtop.eventually_ge_atTop (1000*c)] with N cb cap geo Dh
  intro n deg rough B₂ irr mon bd base large bad M f u T
  let J:=active j R N
  let E:=fun q : Child j R N=>childMass (M:=M) u f (bad q.val)
  let Δ:=(D N)^140*sqrt T
  let W:=1000*c*(D N)^(132:ℝ)
  have dp : 0<D N := zero_lt_one.trans_le geo.1
  have C0 : 0≤(1000:ℝ)*c := mul_nonneg (by norm_num) cp.le
  have W0 : 0≤W := mul_nonneg C0 (rpow_nonneg dp.le _)
  have bound : ∀q : Child j R N,
      (R.source=false → ∀k∈J,
        markedMean u M f (fun Q r s xs=>if bad q.val Q r s xs then bandIncidence j N R k f Q r s xs else 0)≤
          W*(sqrt (E q)/(q.val:ℝ))) ∧
      (R.source=true → ∀p : ℕ,p.Prime → p≤parentAt j R N → N.Coprime p →
        markedMean u M f (fun Q r s xs=>if bad q.val Q r s xs then taggedIncidence j N R p f Q r s xs else 0)≤
          W*(sqrt (E q)/(q.val:ℝ))) := by
    intro q
    let d := childData q
    obtain ⟨a,b⟩:=cb n q.val deg d.2.1.le d.2.2 rough B₂ irr mon bd base large (bad q.val)
    constructor
    · exact fun k h i=>(a k h i).trans_eq (by dsimp only [price,W,E];ring)
    · exact fun k p h i cop=>(b k p h i cop).trans_eq (by dsimp only [price,W,E];ring)
  have sumE : ∑q : Child j R N, sqrt (E q)/(q.val:ℝ)≤(D N)^3*sqrt T := by
    have sch := reciprocalSchwarz E (fun q=>massNonneg u f (bad q.val))
    have hcap := (harmonic R).trans cap.2.1
    have sqr := sqrt_le_sqrt hcap
    have p1 : 1≤(D N)^3 := one_le_pow₀ (n := _) geo.1
    have r : sqrt ((D N)^3)≤(D N)^3 :=
      (sqrt_le_sqrt (le_mul_of_one_le_left (zero_le_one.trans p1) p1)).trans_eq (by rw [←pow_two,sqrt_sq (zero_le_one.trans p1)])
    exact sch.trans (mul_le_mul_of_nonneg_right (sqr.trans r) (sqrt_nonneg _))
  have pay : ((D N)^3*W)*((D N)^3*sqrt T)≤Δ := by
    have C := mul_le_mul_of_nonneg_right Dh (rpow_nonneg dp.le (132:ℝ))
    have one : 1≤D N := geo.1
    have mid : (D N)*(D N)^(132:ℝ)=(D N)^(133:ℝ) := calc
      _ = (D N)^(1:ℝ)*(D N)^(132:ℝ) := by rw [rpow_one]
      _ = _ := by rw [←rpow_add dp]; norm_num
    have eq : (D N)^(139:ℝ)=(D N)^3*((D N)*((D N)^(132:ℝ)))*(D N)^3 := by
      rw [mid,←rpow_natCast (D N) 3,←rpow_add dp,←rpow_add dp]
      norm_num
    calc
      _ ≤ ((D N)^3*((D N)*(D N)^(132:ℝ)))*((D N)^3*sqrt T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C (pow_nonneg dp.le _))
          (mul_nonneg (pow_nonneg dp.le _) (sqrt_nonneg _))
      _ = (D N)^(139:ℝ)*sqrt T := by rw [eq];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        rw [←rpow_natCast]
        exact rpow_le_rpow_of_exponent_le one (by norm_num)) (sqrt_nonneg _)
  constructor
  · intro internal
    unfold inherited
    rw [AuxiliaryCleanTape.sum]
    have term (q : Child j R N) :
        tapeMean u M (n+2) (fun Q r xs=>∑s : ZMod q.val,if marked Q r (f Q r) s xs then
            if bad q.val Q r s xs then ∑k∈J,bandIncidence j N R k f Q r s xs else 0 else 0)≤
          (D N)^3*(W*(sqrt (E q)/(q.val:ℝ))) := by
      have eq (Q r : ℕ) (xs : List (Option ℤ)) :
          (∑s : ZMod q.val,if marked Q r (f Q r) s xs then
            if bad q.val Q r s xs then ∑k∈J,bandIncidence j N R k f Q r s xs else 0 else 0)=
            ∑k∈J,∑s : ZMod q.val,if marked Q r (f Q r) s xs then
              if bad q.val Q r s xs then bandIncidence j N R k f Q r s xs else 0 else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro s _
        by_cases rt : marked Q r (f Q r) s xs <;> by_cases c : bad q.val Q r s xs <;>
          simp only [rt,c,if_true,if_false,sum_const_zero]
      simp_rw [eq]
      rw [AuxiliaryCleanTape.sum]
      simp only [AuxiliaryCleanTape.marked]
      have s := sum_le_sum (s:=J) (fun k hk=>(bound q).1 internal k hk)
      simp only [sum_const,nsmul_eq_mul] at s
      exact s.trans (mul_le_mul_of_nonneg_right cap.1
        (mul_nonneg W0 (div_nonneg (sqrt_nonneg _) (Nat.cast_nonneg _))))
    apply (sum_le_sum (fun q _=>term q)).trans
    simp only [←mul_sum]
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_left sumE (mul_nonneg (pow_nonneg dp.le _) W0)).trans pay
  · intro src p pr tag cop
    unfold inheritedSource
    rw [AuxiliaryCleanTape.sum]
    simp only [AuxiliaryCleanTape.marked]
    have x := sum_le_sum (s:=univ) (fun q _=>(bound q).2 src p pr tag cop)
    rw [←mul_sum] at x
    have larger : W≤(D N)^3*W := le_mul_of_one_le_left W0 (one_le_pow₀ (n := _) geo.1)
    exact x.trans ((mul_le_mul larger sumE (sum_nonneg (fun _ _=>div_nonneg (sqrt_nonneg _) (Nat.cast_nonneg _)))
      (mul_nonneg (pow_nonneg dp.le _) W0)).trans pay)

end LateAuxiliaryRecurrenceWeights
set_option linter.hashCommand false in
#print axioms LateAuxiliaryRecurrenceWeights.original
