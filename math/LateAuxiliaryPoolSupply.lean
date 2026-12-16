module

public import LateAuxiliarySourceSupply
public import OriginalAuxiliaryPool

@[expose] public section

/-! Astra 6.2. One original list of independent late auxiliary fields
simultaneously covers every possible demanded prime before any pivot is chosen. -/
noncomputable section
namespace LateAuxiliaryPoolSupply
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open LateAuxiliarySchedule LateAuxiliaryDensity
open LateAuxiliaryRecursiveSearch (status)
open LateAuxiliaryExecutedSchedule (rest firstCap)
open LateAuxiliaryExecutionCounts (good)
open LateAuxiliaryRowDebit (sourceBad)
open LateAuxiliaryPrimeMoments (Setup)
open LateAuxiliaryPhysicalLaw (raw mark setup)
open OriginalAuxiliaryPool (FieldDraw one pool simultaneous)
open PrivateVirtualUniform (indicator)
open FiniteExpectation OriginalFieldLaw
open AuxiliaryCleanTape (tapeMean)
open AuxiliaryPrintedScales (alphabet)
open MainPrivateGenusLimit (Rough)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 26500

def targets (j N : ℕ) :=
  AuxiliaryScheduleBounds.intervalPrimes (baseCut j N) (alphabet mainD 1024 N)

def succeeds {j N n : ℕ} [NeZero N] (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (jp : 0<N.size)
    (p : ℕ) (z : FieldDraw) : Prop :=
  PhysicalAcceptedMoments.accept (N:=N) z.1 z.2.1 (f z.1 z.2.1) z.2.2 ∧
    good j N z.1 z.2.1 (first j) (.source p) (f z.1 z.2.1) z.2.2 (status j N f jp (rest j)) jp

theorem oneSlot (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀n p : ℕ,n+2=fieldDegree j N → 0<N → Odd N → Rough N →
    p.Prime → baseCut j N<p → p≤alphabet mainD 1024 N →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N)),
    let jp : 0<N.size := (by decide : 0<64).trans_le large
    let u:=AuxiliaryActualRootLaw.sampler N large
    one u (fieldHeight j N) (n+2) (fun z=>indicator (¬succeeds (j:=j) base.form jp p z))≤1/2 := by
  filter_upwards [LateAuxiliarySourceSupply.source rh grh late 1 zero_lt_one,
    LateAuxiliaryPhysicalPrimeMoments.setupRate rh late 1 zero_lt_one,
    Dtop.eventually_ge_atTop 4,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 64]
    with N source accept D4 H64
  intro nz n p deg pos odd rough pp above below B₂ irr mon bd base large env jp u
  let f:=base.form
  let M:=fieldHeight j N
  let A:=fun Q r xs=>PhysicalAcceptedMoments.accept (N:=N) Q r (f Q r) xs
  let bad:=fun Q r xs=>sourceBad (j:=j) (first j) p jp f (status j N f jp (rest j)) Q r xs
  have req : requests j (first j) N 1 p := by
    exact ⟨below.trans (firstCap j N).symm.le,
      by rw [←LateAuxiliaryWindow.alphabetEq]; exact Nat.pow_pos (by decide)⟩
  let S : Setup j N:=⟨pos,odd,rough,n,deg,B₂,base,first j,firstInTable j,1,Or.inl rfl,p,pp.pos,req,env⟩
  let T:=S.data
  let X:=fun z : PhysicalRootedLaw.Tape×ZMod T.q=>setup T z.1
  let m:=PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
  have mEq : m=1 := Eq.trans (LateAuxiliaryPhysicalLaw.unmarkedCount T rfl (fun _=>1)) ((raw T).mean_const 1)
  have mp : 0<m := mEq.symm ▸ zero_lt_one
  let J:=PhysicalRootedLaw.rooted (raw T) (mark T) mp
  have rate : 1-J.prob X≤16*exp (-H N) := by
    simpa only [one_mul] using (accept S).2.2 mp |>.2
  have decomp :
      J.prob X=tapeMean u M (n+2) (fun Q r xs=>if A Q r xs then 1 else 0) := by
    have eq : J.prob X=PhysicalRootedLaw.count (raw T) (mark T) (fun z=>if X z then 1 else 0)/m :=
      PhysicalRootedLaw.mean (raw T) (mark T) mp _
    rw [eq,mEq,div_one]
    exact LateAuxiliaryPhysicalCountFit.ownNumerator T rfl (fun Q r xs=>if A Q r xs then 1 else 0)
  have left : tapeMean u M (n+2) (fun Q r xs=>if A Q r xs then (0:ℝ) else 1)≤16*exp (-H N) := by
    have eq (Q r : ℕ) (xs : List (Option ℤ)) :
        (if A Q r xs then (0:ℝ) else 1)+(if A Q r xs then (1:ℝ) else 0)=1 := by split <;> simp
    have t := AuxiliaryCleanTape.add u M (n+2) (fun Q r xs=>if A Q r xs then 0 else 1)
      (fun Q r xs=>if A Q r xs then 1 else 0)
    simp_rw [eq] at t
    rw [AuxiliaryCleanTape.constantOnField,FifthOwnRationalPopulation.meanConst M env,←decomp] at t
    linarith only [rate,t]
  have right : tapeMean u M (n+2) (fun Q r xs=>if bad Q r xs then (1:ℝ) else 0)≤(D N)^(-1:ℝ) :=
    source n p deg pos odd rough pp above below B₂ irr mon bd base large env
  have elem (Q r : ℕ) (xs : List (Option ℤ)) :
      indicator (¬succeeds (j:=j) f jp p (Q,r,xs))≤(if A Q r xs then (0:ℝ) else 1)+
        (if bad Q r xs then 1 else 0) := by
    by_cases saved : PhysicalAcceptedMoments.accept (N:=N) Q r (f Q r) xs <;> by_cases C : good j N Q r (first j) (.source p) (f Q r) xs (status j N f jp (rest j)) jp <;>
      simp [indicator,succeeds,A,bad,sourceBad,saved,C]
  have h := AuxiliaryCleanTape.mono u M (n+2) (fun Q _ r _ xs _=>elem Q r xs)
  rw [AuxiliaryCleanTape.add] at h
  have h₁ : 16*exp (-H N)≤1/4 := by
    rw [exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    linarith only [H64,add_one_le_exp (H N)]
  have h₂ : (D N)^(-1:ℝ)≤1/4 := by
    rw [rpow_neg (show 0≤D N by linarith only [D4]),rpow_one,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) D4
  exact h.trans ((add_le_add (left.trans h₁) (right.trans h₂)).trans (by norm_num))

theorem cover (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀n : ℕ,n+2=fieldDegree j N → 0<N → Odd N → Rough N →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N)),
    let jp : 0<N.size := (by decide : 0<64).trans_le large
    let u:=AuxiliaryActualRootLaw.sampler N large
    pool u (fieldHeight j N) (n+2) N.size (fun xs=>
      indicator (∃p∈targets j N,∀x∈xs,¬succeeds (j:=j) base.form jp p x))≤
      (alphabet mainD 1024 N:ℝ)*(1/2:ℝ)^N.size := by
  filter_upwards [oneSlot rh grh late] with N slot
  intro nz n deg pos odd rough B₂ irr mon bd base large env jp u
  let J:=targets j N
  have b := simultaneous u (fieldHeight j N) (n+2) J env N.size
    (fun p x=>¬succeeds (j:=j) base.form jp p x) (1/2) (fun p pm=>by
      obtain ⟨iv,pp⟩:=mem_filter.mp pm
      exact slot n p deg pos odd rough pp (mem_Ioc.mp iv).1 (mem_Ioc.mp iv).2 B₂ irr mon bd base large env)
  have count : (J.card:ℝ)≤(alphabet mainD 1024 N:ℝ) := by
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans ((Nat.card_Ioc _ _).trans_le (Nat.sub_le _ _))
  exact b.trans (mul_le_mul_of_nonneg_right count (pow_nonneg (by norm_num) _))

end LateAuxiliaryPoolSupply
set_option linter.hashCommand false in
#print axioms LateAuxiliaryPoolSupply.oneSlot
set_option linter.hashCommand false in
#print axioms LateAuxiliaryPoolSupply.cover
