module

public import LateAuxiliaryRecurrenceWeights
public import LateAuxiliaryOrdinaryDirect
import all FifthIncomingDebit

@[expose] public section

/-! Astra 6.2. Sum the lost good-parent incidences and the true direct
failures on the actual pre-setup field law at one generated row. -/
noncomputable section
namespace LateAuxiliaryRowDebit
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryExecutionCounts (State good phase nativeMean)
open LateAuxiliaryExecutedTree (children Child childData)
open LateAuxiliaryParentExchange (Parent inherited inheritedSource exchange sourceExchange)
open LateAuxiliaryIncomingBudget (active own)
open LateAuxiliaryOwnDebitReference (lossFactor lp floorConstant)
open LateAuxiliaryParentLoss (weightedLoss)
open LateAuxiliaryOrdinaryDirect (test notTest)
open AuxiliaryCleanTape (tapeMean)
open AuxiliaryPrintedScales (alphabet)
open MainPrivateGenusLimit (Rough)
open private decoded from FifthIncomingDebit
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 14500000
set_option maxRecDepth 33500
local instance {k : ℕ} (p : Parent k) : Fact p.val.Prime := ⟨(mem_filter.mp p.property).2⟩
local instance {k : ℕ} (p : Parent k) : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
local instance {j N : ℕ} {R : Row} (q : Child j R N) : Fact q.val.Prime := ⟨(childData q).1⟩

def factor (N : ℕ) := (D N)^144
def seed (N : ℕ) := (D N)^(-7*B N)

def activeBad {j N n : ℕ} (R : Row) (jp : 0<N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (later : State) : State :=
  fun q Q r s xs=>¬good j N Q r R (.internal q s) (f Q r) xs later jp

def debited {j N n : ℕ} (R : Row) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : State) :=
  ∑k∈active j R N,∑l : Parent k,markedMean (q:=l.val) u (fieldHeight j N) f
    (fun Q r s xs=>if bad l.val Q r s xs then (1:ℝ)/(l.val:ℝ) else 0)

private theorem readDebited {j N n : ℕ} (R : Row) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : State) :
    tapeMean u (fieldHeight j N) (n+2) (fun Q r xs=>
      ∑k∈active j R N,∑l : Parent k,∑s : ZMod l.val,if marked Q r (f Q r) s xs then
        if bad l.val Q r s xs then (1:ℝ)/l.val else 0 else 0)=debited (j:=j) (N:=N) R u f bad := by
  rw [AuxiliaryCleanTape.sum,debited]
  apply sum_congr rfl
  intro k _
  rw [AuxiliaryCleanTape.sum]
  apply sum_congr rfl
  intro l _
  rfl

private theorem shapePrice : ∀ᶠ N : ℕ in atTop,
    0≤seed N ∧ 1≤factor N ∧
    LateAuxiliaryDirectPrice.coefficient*(D N)^3≤factor N ∧
    lossFactor*(D N)^140≤factor N ∧ LateAuxiliaryDirectPrice.coefficient≤factor N := by
  filter_upwards [geometry,Dtop.eventually_ge_atTop
    (max LateAuxiliaryDirectPrice.coefficient lossFactor)] with N geo wide
  have dp : 0<D N := zero_lt_one.trans_le geo.1
  have Q := (le_max_left _ _).trans wide
  have C := (le_max_right _ _).trans wide
  have prod (a : ℕ) (ha : a+1≤144) : (D N)*(D N)^a≤(D N)^144 := by
    rw [mul_comm,←pow_succ]
    exact pow_le_pow_right₀ geo.1 ha
  exact ⟨rpow_nonneg dp.le _,one_le_pow₀ (n := _) geo.1,
    (mul_le_mul_of_nonneg_right Q (pow_nonneg dp.le _)).trans (prod 3 (by decide)),
    (mul_le_mul_of_nonneg_right C (pow_nonneg dp.le _)).trans (prod 140 (by decide)),
    Q.trans (by rw [←pow_one (D N)];exact pow_le_pow_right₀ geo.1 (by decide))⟩

theorem internal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) (hr : R.source=false) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=fieldDegree j N → 0<N → Odd N → Rough N →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N))
      (later : State),
    let jp : 0<N.size := (by decide : 0<64).trans_le large
    let u:=AuxiliaryActualRootLaw.sampler N large
    let f:=base.form
    debited (j:=j) (N:=N) R u f (activeBad (j:=j) (N:=N) R jp f later) ≤
      factor N*(seed N+sqrt (LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) R u f later)) := by
  filter_upwards [LateAuxiliaryRecurrenceWeights.original rh grh late row,
    LateAuxiliaryOwnDebitReference.physical rh grh late row,
    LateAuxiliaryOrdinaryDirect.original rh grh late row,LateAuxiliaryExecutedSchedule.widths late,
    LateAuxiliaryWindow.scales late row,LateAuxiliaryRecurrenceWeights.caps late row,
    LateAuxiliaryPrimePrices.actual late 1 zero_lt_one,shapePrice] with N charge ownLaw direct shape scales caps big prices
  intro n deg pos odd rough B₂ irr mon bd base large env later jp u f
  let J:=active j R N
  let M:=fieldHeight j N
  let E:=LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) R u f later
  let y:=baseCut j N
  let W:=childAt j R N
  let top:=alphabet mainD 2048 N
  let Fail:=activeBad (j:=j) (N:=N) R jp f later
  let Own:State:=fun q Q r s xs=>test (j:=j) R 1 Q r s (f Q r) jp xs
  have w := shape R row
  have hi : parentAt j R N≤top := scales.2.2.2.2.1
  have cut : y≤top := w.2.2.2.1.trans (w.2.2.2.2.le.trans hi)
  have small (l : ℕ) (lp : l.Prime) (le : l≤y) : ¬l∣N :=
    rough l lp ((big l lp.pos (le.trans cut)).2.2.2.1)
  have bandCaps (k : ℕ) (hk : k∈J) (l : Parent k) :
      y≤l.val ∧ l.val≤parentAt j R N := by
    obtain ⟨left,right⟩:=LateAuxiliaryIncomingBudget.edges hk
    have inBand := mem_Ioc.mp (mem_filter.mp l.property).1
    have xx : W≤2^k := (alphabetEq j R N).symm.le.trans left
    exact ⟨w.2.2.2.1.trans (xx.trans inBand.1.le),inBand.2.trans right⟩
  have reqAt (l : ℕ) (L : l≤parentAt j R N) : requests j R N l 1 := by
    simp only [requests,hr,Bool.false_eq_true,if_false,true_and]
    exact L
  have point (Q : ℕ) (hq : Q∈fieldPrimes M) (r : ℕ) (hs : r∈offsets M) (xs : List (Option ℤ))
      (len : xs.length=n+2) :
    (∑k∈J,∑l : Parent k,∑s : ZMod l.val,if marked Q r (f Q r) s xs then
      if Fail l.val Q r s xs then (1:ℝ)/l.val else 0 else 0)≤
    (∑k∈J,∑l : Parent k,∑s : ZMod l.val,if marked Q r (f Q r) s xs then
      if Own l.val Q r s xs then (1:ℝ)/l.val else 0 else 0)+lossFactor*inherited j N R J f later Q r xs := by
    have pbar (k : ℕ) (hk : k∈J) (l : Parent k) (s : ZMod l.val) :
        (if marked Q r (f Q r) s xs then if Fail l.val Q r s xs then (1:ℝ)/l.val else 0 else 0)≤
        (if marked Q r (f Q r) s xs then if Own l.val Q r s xs then (1:ℝ)/l.val else 0 else 0)+
        lossFactor*(if marked Q r (f Q r) s xs then weightedLoss j N Q r R (.internal l.val s) (f Q r) xs later else 0) := by
      by_cases root : marked Q r (f Q r) s xs
      · rw [if_pos root,if_pos root,if_pos root]
        have p : l.val.Prime := (mem_filter.mp l.property).2
        obtain ⟨l0,l1⟩:=bandCaps k hk l
        have edge : W≤2^k := (alphabetEq j R N).symm.le.trans (LateAuxiliaryIncomingBudget.edges hk).1
        have val : (AuxiliaryExecutedFrame.Mode.internal l.val s).valid y :=
          ⟨p,(w.2.2.2.1.trans edge).trans_lt (mem_Ioc.mp (mem_filter.mp l.property).1).1⟩
        let O:=Own l.val Q r s xs
        have done := ((FifthIncomingDebit.markSupport (f Q r) s root.1 len).mp root).1
        have refLaw := ownLaw n l.val 1 deg (by decide) (Nat.coprime_one_right _)
          (Or.inr ⟨p,l0⟩) (reqAt _ l1) small B₂ mon irr bd base jp
        have price := LateAuxiliaryParentLoss.pointwise (j:=j) (Q:=Q) (r:=r) (.internal l.val s)
          (f Q r) xs later jp p.pos refLaw.1 O
          (fun x z=>x (Or.inl (Or.inl z))) (fun pass=>by
            obtain ⟨live,enough,low,high⟩:=notTest R (.internal l.val s) (f Q r) xs jp val len done (Or.inr root) pass
            exact ⟨enough,low,high,refLaw.2 Q hq r hs live s (Or.inr root.1) enough⟩)
        by_cases hf : ¬good j N Q r R (.internal l.val s) (f Q r) xs later jp <;>
          by_cases ho : Own l.val Q r s xs <;>
          simpa only [Fail,activeBad,O,AuxiliaryExecutedFrame.Mode.parent,hf,ho,if_true,if_false] using price
      · simp only [if_neg root,mul_zero,add_zero,le_refl]
    have A := sum_le_sum (s:=J) (fun k hk=>sum_le_sum (s:=(univ : Finset (Parent k)))
      (fun l _=>sum_le_sum (s:=(univ : Finset (ZMod l.val))) (fun s _=>pbar k hk l s)))
    simp only [sum_add_distrib,←mul_sum] at A
    apply A.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ lp.le
    apply exchange J f later xs len
    · intro q
      exact (primeCoprime (childData q).1 (fieldPrimeData hq).1
        ((childData q).2.2.trans_lt ((show W≤3*M/4 from (w.1.trans (Nat.div_le_self _ _)).trans w.2.1).trans_lt (fieldPrimeData hq).2.1))).symm
    · intro q
      exact rough q.val (childData q).1 ((big q.val (childData q).1.pos
        ((childData q).2.2.trans (w.2.2.2.2.le.trans hi))).2.2.2.1)
    · exact (base.valid Q hq r hs).2.2.2.1
  have integral := AuxiliaryCleanTape.mono u M (n+2) point
  rw [AuxiliaryCleanTape.add,AuxiliaryCleanTape.scale,readDebited,readDebited] at integral
  have hDirect : debited (j:=j) (N:=N) R u f Own≤LateAuxiliaryDirectPrice.coefficient*seed N*(D N)^3 := by
    unfold debited
    have dEach (k : ℕ) (hk : k∈J) (l : Parent k) :
        markedMean u M f (fun Q r (s : ZMod l.val) xs=>if Own l.val Q r s xs then (1:ℝ)/l.val else 0)≤
        LateAuxiliaryDirectPrice.coefficient*seed N*((1:ℝ)/l.val) := by
      have b := bandCaps k hk l
      have p : l.val.Prime := (mem_filter.mp l.property).2
      have d := (direct n l.val 1 deg (by decide) (Nat.coprime_one_left _) (Or.inr ⟨p,b.1⟩)
        (reqAt _ b.2) pos odd rough B₂ mon irr bd base large env).1 p
      have eq :
          (fun Q r (s : ZMod l.val) xs=>if Own l.val Q r s xs then (1:ℝ)/l.val else 0)=
          (fun Q r s xs=>(1/l.val:ℝ)*(if Own l.val Q r s xs then 1 else 0)) := by
        funext Q r s xs
        split <;> simp
      rw [eq,scaleOnMarks]
      exact (mul_le_mul_of_nonneg_left d (one_div_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by unfold seed;ring)
    have sum := sum_le_sum (s:=J) (fun k hk=>sum_le_sum (s:=univ) (fun l _=>dEach k hk l))
    simp only [←mul_sum] at sum
    have Harm (k : ℕ) : (∑l : Parent k,(1:ℝ)/l.val)≤1 := by
      calc
        _ = ∑l∈AuxiliaryIncomingReferenceBudget.band k,(1:ℝ)/l :=
          (Finset.sum_attach (AuxiliaryIncomingReferenceBudget.band k) (fun l : ℕ=>(1:ℝ)/l))
        _ ≤ 1 := AuxiliaryIncomingReferenceBudget.harmonic k
    have all := sum_le_sum (s:=J) (fun k _=>Harm k)
    simp only [sum_const,nsmul_eq_mul,mul_one] at all
    exact sum.trans (mul_le_mul_of_nonneg_left (all.trans caps.1)
      (mul_nonneg (by unfold LateAuxiliaryDirectPrice.coefficient LateAuxiliaryTailAtFibre.residualPrice; positivity) prices.1))
  have lift := charge n deg small B₂ irr mon bd base large later
  have i := integral.trans (add_le_add hDirect (mul_le_mul_of_nonneg_left (lift.1 hr) lp.le))
  have d := mul_le_mul_of_nonneg_right prices.2.2.1 prices.1
  have r := mul_le_mul_of_nonneg_right prices.2.2.2.1 (sqrt_nonneg E)
  exact i.trans (by rw [mul_add]; exact add_le_add (by rw [mul_right_comm]; exact d) (by rw [←mul_assoc]; exact r))

def sourceBad {j N n : ℕ} [NeZero N] (R : Row) (p : ℕ) (jp : 0<N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (later : State)
    (Q r : ℕ) (xs : List (Option ℤ)) : Prop :=
  PhysicalAcceptedMoments.accept (N:=N) Q r (f Q r) xs ∧ ¬good j N Q r R (.source p) (f Q r) xs later jp

theorem source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) (hr : R.source=true) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀n p : ℕ,n+2=fieldDegree j N → 0<N → Odd N → Rough N →
    p.Prime → baseCut j N<p → p≤parentAt j R N →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N))
      (later : State),
    let jp : 0<N.size := (by decide : 0<64).trans_le large
    let u:=AuxiliaryActualRootLaw.sampler N large
    let f:=base.form
    tapeMean u (fieldHeight j N) (n+2) (fun Q r xs=>if sourceBad (j:=j) R p jp f later Q r xs then 1 else 0)≤
      factor N*(seed N+sqrt (LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) R u f later)) := by
  filter_upwards [LateAuxiliaryRecurrenceWeights.original rh grh late row,LateAuxiliaryOwnDebitReference.physical rh grh late row,
    LateAuxiliaryOrdinaryDirect.original rh grh late row,LateAuxiliaryExecutedSchedule.widths late,
    LateAuxiliaryWindow.scales late row,LateAuxiliaryPrimePrices.actual late 1 zero_lt_one,shapePrice]
    with N charge ownLaw direct shape scales big prices
  intro nz n p deg pos odd rough prime low high B₂ irr mon bd base large env later jp u f
  let M:=fieldHeight j N
  let E:=LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) R u f later
  let y:=baseCut j N
  let W:=childAt j R N
  let top:=alphabet mainD 2048 N
  let Own:=fun Q r xs=>test (j:=j) R p Q r (0:ZMod 1) (f Q r) jp xs
  let G:=fun Q r xs=>inheritedSource j N R p f later Q r xs
  have w := shape R row
  have hi : parentAt j R N≤top := scales.2.2.2.2.1
  have cut : y≤top := low.le.trans (high.trans hi)
  have small (l : ℕ) (lp : l.Prime) (le : l≤y) : ¬l∣N :=
    rough l lp ((big l lp.pos (le.trans cut)).2.2.2.1)
  have cp : N.Coprime p := (prime.coprime_iff_not_dvd.mpr (rough p prime ((big p prime.pos (high.trans hi)).2.2.2.1))).symm
  let m:=AuxiliaryExecutedFrame.Mode.source p
  have valid : m.valid y := ⟨prime,low⟩
  have req : requests j R N 1 p := by
    simp only [requests,hr,if_true]
    exact ⟨high,by rw [←alphabetEq]; exact Nat.pow_pos (by decide)⟩
  have refLaw := ownLaw n 1 p deg prime.pos cp (Or.inl rfl) req small B₂ mon irr bd base jp
  have point (Q : ℕ) (hq : Q∈fieldPrimes M) (r : ℕ) (hs : r∈offsets M)
      (xs : List (Option ℤ)) (len : xs.length=n+2) :
      (if sourceBad (j:=j) R p jp f later Q r xs then (1:ℝ) else 0)≤
      (if Own Q r xs then (1:ℝ) else 0)+lossFactor*G Q r xs := by
    by_cases saved : PhysicalAcceptedMoments.accept (N:=N) Q r (f Q r) xs
    · have complete := (PhysicalFieldSetup.returned _ _ _ _ _ saved).complete
      have done := (decoded len).mp complete
      have price := LateAuxiliaryParentLoss.pointwise (j:=j) (Q:=Q) (r:=r) m (f Q r) xs later jp (by norm_num [m,AuxiliaryExecutedFrame.Mode.parent]) refLaw.1 (Own Q r xs)
        (fun t n=>t (Or.inl (Or.inl n))) (fun pass=>by
          obtain ⟨alive,enough,z0,z1⟩:=notTest R m (f Q r) xs jp valid len done (Or.inl rfl) pass
          exact ⟨enough,z0,z1,refLaw.2 Q hq r hs alive 0 (Or.inl rfl) enough⟩)
      have swap := sourceExchange (p:=p) f later xs len done
        (fun q=>(primeCoprime (childData q).1 (fieldPrimeData hq).1
          ((childData q).2.2.trans_lt ((show W≤3*M/4 from (w.1.trans (Nat.div_le_self _ _)).trans w.2.1).trans_lt (fieldPrimeData hq).2.1))).symm)
        (fun q=>rough q.val (childData q).1 ((big q.val (childData q).1.pos
          ((childData q).2.2.trans (w.2.2.2.2.le.trans hi))).2.2.2.1))
        (base.valid Q hq r hs).2.2.2.1
      rw [swap] at price
      simpa only [sourceBad,saved,true_and,m,AuxiliaryExecutedFrame.Mode.parent,Nat.cast_one,div_one] using price
    · have nonneg : 0≤G Q r xs := by
        apply sum_nonneg
        intro q _
        apply sum_nonneg
        intro t _
        by_cases root : marked Q r (f Q r) t xs <;> by_cases hit : later q.val Q r t xs <;>
          simp [root,hit]
        unfold LateAuxiliaryIncomingDebit.taggedIncidence
        apply mul_nonneg (one_div_nonneg.mpr refLaw.1.le)
        unfold LateAuxiliaryIncomingDebit.incidence
        split <;> positivity
      simp only [sourceBad,saved,false_and,if_false]
      exact add_nonneg (by split <;> norm_num) (mul_nonneg lp.le nonneg)
  have integral := AuxiliaryCleanTape.mono u M (n+2) point
  rw [AuxiliaryCleanTape.add,AuxiliaryCleanTape.scale] at integral
  have d := (direct n 1 p deg prime.pos (Nat.coprime_one_right _) (Or.inl rfl) req pos odd rough
    B₂ mon irr bd base large env).2 rfl
  have lift := (charge n deg small B₂ irr mon bd base large later).2 hr p prime high cp
  have h := integral.trans (add_le_add d (mul_le_mul_of_nonneg_left lift lp.le))
  have a := mul_le_mul_of_nonneg_right prices.2.2.2.2 prices.1
  have i := mul_le_mul_of_nonneg_right prices.2.2.2.1 (sqrt_nonneg E)
  exact h.trans (by rw [mul_add]; exact add_le_add a (by rw [←mul_assoc]; exact i))

end LateAuxiliaryRowDebit
set_option linter.hashCommand false in
#print axioms LateAuxiliaryRowDebit.internal

set_option linter.hashCommand false in
#print axioms LateAuxiliaryRowDebit.source
