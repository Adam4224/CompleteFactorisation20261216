module

public import LateAuxiliaryFiniteRecurrence
public import AuxiliaryPrintedFieldSupply

@[expose] public section

/-! Astra 6.2. The exact finite late auxiliary recursion has an arbitrarily
small fixed-polynomial source loss under the original field law. -/
noncomputable section
namespace LateAuxiliarySourceSupply
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open LateAuxiliarySchedule
open LateAuxiliaryExecutedSchedule
open LateAuxiliaryRecursiveSearch (status restRows)
open LateAuxiliaryRowDebit (debited seed factor activeBad sourceBad)
open LateAuxiliaryFiniteRecurrence (across childEq nonneg step nil)
open LateAuxiliaryExecutionCounts (State)
open AuxiliaryCleanTape (tapeMean)
open MainPrivateGenusLimit (Rough)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 26000

abbrev majorant (N : ℕ) := AuxiliaryPrintedFieldSupply.majorant (seed N) (2*factor N)

private theorem price (L : ℕ) {C : ℝ} (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀k≤L,majorant N k≤1 ∧ majorant N (k+1)≤(D N)^(-C) := by
  filter_upwards [geometry,Dtop.eventually_ge_atTop 16,
    OriginalWeightedExcess.reserveTop.eventually_ge_atTop ((C+289)*(2:ℝ)^L/7)] with N g d16 huge
  let D₀ := D N
  let K := 2*factor N
  let δ := seed N
  have dp : 0<D₀ := zero_lt_one.trans_le g.1
  have B0 : 0≤B N := (div_nonneg (mul_nonneg (by linarith only [Cp]) (pow_nonneg (by norm_num) _)) (by norm_num)).trans huge
  have δ0 : 0<δ := rpow_pos_of_pos dp _
  have δ1 : δ≤1 := rpow_le_one_of_one_le_of_nonpos g.1 (by linarith only [B0])
  have K1 : 1≤K := (by norm_num : (1:ℝ)≤2).trans
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (n := _) g.1))
  have bound (k : ℕ) := AuxiliaryScheduleBounds.iteration δ0 δ1 K1 (majorant N) rfl (fun _=>le_rfl) k
  have paid (k : ℕ) (hk : k≤L) : 4*K^2*δ^(1/(2:ℝ)^k)≤D₀^(-C) := by
    have num : (C+289)*(2:ℝ)^L≤7*B N := by
      have m := (div_le_iff₀ (by norm_num : (0:ℝ)<7)).mp huge
      linarith only [m]
    have den := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk
    have er : -7*B N*(1/(2:ℝ)^k)≤ -(C+289) := by
      rw [mul_one_div]
      apply (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) _)).mpr
      have h := mul_le_mul_of_nonneg_left den (by linarith only [Cp] : 0≤C+289)
      linarith only [h,num]
    have pow := rpow_le_rpow_of_exponent_le g.1 er
    have eq : 4*K^2=(16:ℝ)*D₀^(288:ℝ) := by
      dsimp only [K,factor,D₀]
      have same : (D N)^(288:ℝ)=(D N)^(288:ℕ) := by
        simpa only [Nat.cast_ofNat] using (rpow_natCast (D N) 288)
      rw [same,mul_pow,←pow_mul,show 144*2=288 by decide]
      ring
    rw [eq]
    change (16*D₀^(288:ℝ))*(D₀^(-7*B N))^(1/(2:ℝ)^k)≤D₀^(-C)
    rw [←rpow_mul dp.le]
    calc
      _ ≤ 16*D₀^(288:ℝ)*D₀^(-(C+289)) :=
        mul_le_mul_of_nonneg_left pow (mul_nonneg (by norm_num) (rpow_nonneg dp.le _))
      _ ≤ D₀*D₀^(288:ℝ)*D₀^(-(C+289)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d16 (rpow_nonneg dp.le _)) (rpow_nonneg dp.le _)
      _ = D₀^(-C) := by
        nth_rw 1 [←rpow_one D₀]
        rw [←rpow_add dp,←rpow_add dp]
        congr 1;ring
  intro k hk
  refine ⟨?_,(bound k).trans (paid k hk)⟩
  cases k with
  | zero => exact zero_le_one
  | succ t =>
    exact ((bound t).trans (paid t ((Nat.le_succ t).trans hk))).trans
      (rpow_le_one_of_one_le_of_nonpos g.1 (neg_nonpos.mpr Cp.le))

private def Chain (j : ℕ) : List Row→Prop
  | []=>True
  | R::rs=>ClosedLinks j R rs ∧ Chain j rs

private theorem fromLinks {j : ℕ} (R : Row) (rs : List Row) (h : ClosedLinks j R rs) : Chain j rs := by
  induction rs generalizing R with
  | nil => trivial
  | cons r rs ih => exact ⟨h.2.2.2,ih r h.2.2.2⟩

private theorem allDepth {j N n : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (jp : 0<N.size) (L : ℕ)
    (geo : ∀R∈table j,baseCut j N≤childAt j R N ∧ childAt j R N≤parentAt j R N)
    (prices : ∀R∈table j,R.source=false → ∀bad : State,
      debited (j:=j) (N:=N) R u f (activeBad (j:=j) (N:=N) R jp f bad)≤factor N*(seed N+sqrt (LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) R u f bad)))
    (one : ∀k≤L,majorant N k≤1) (a1 : 1≤factor N) (s0 : 0≤seed N) :
    ∀rs : List Row,rs.length≤L → (∀R∈rs,R∈table j ∧ R.source=false) → Chain j rs →
      across (j:=j) u f jp rs≤majorant N rs.length := by
  intro rs
  induction rs with
  | nil => intro _ _ _; rw [LateAuxiliaryFiniteRecurrence.nil]; exact le_rfl
  | cons R tail ih =>
    intro len box chain
    obtain ⟨row,internal⟩:=box R (List.mem_cons_self)
    have link : ClosedLinks j R tail := chain.1
    have tlen : tail.length≤L := by simpa only [List.length_cons] using (Nat.le_of_lt (Nat.lt_of_succ_le len))
    have a := ih tlen (fun r hr=>box r (List.mem_cons_of_mem _ hr)) chain.2
    let T:=across (j:=j) u f jp tail
    have T0 : 0≤T := nonneg u f jp tail
    have sT : T≤sqrt T := by
      have t1 : T≤1 := a.trans (one tail.length tlen)
      calc
        T = sqrt (T^2) := (sqrt_sq T0).symm
        _ ≤ sqrt T := sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_right t1 T0])
    have q:=step u f jp R tail link (geo R row) (prices R row internal (status j N f jp tail))
    change across (j:=j) u f jp (R::tail)≤majorant N (tail.length+1)
    refine q.trans ?_
    have sum0 : 0≤seed N+sqrt (majorant N tail.length) := add_nonneg s0 (sqrt_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add_right (sqrt_le_sqrt a) (seed N)) (zero_le_one.trans a1)
    have h₂ := sT.trans (sqrt_le_sqrt a)
    have hp : T+factor N*(seed N+sqrt T)≤(2*factor N)*(seed N+sqrt (majorant N tail.length)) := by
      have h := h₂.trans ((le_add_of_nonneg_left s0).trans (le_mul_of_one_le_left sum0 a1))
      exact (add_le_add h h₁).trans_eq (by ring)
    exact hp

theorem source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀n p : ℕ,n+2=fieldDegree j N → 0<N → Odd N → Rough N →
    p.Prime → baseCut j N<p → p≤AuxiliaryPrintedScales.alphabet mainD 1024 N →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N)),
    let jp : 0<N.size := (by decide : 0<64).trans_le large
    let u:=AuxiliaryActualRootLaw.sampler N large
    let f:=base.form
    tapeMean u (fieldHeight j N) (n+2) (fun Q r xs=>
      if sourceBad (j:=j) (first j) p jp f (status j N f jp (rest j)) Q r xs then 1 else 0)≤(D N)^(-C) := by
  let L:=(rest j).length
  let rows:=(rest j).toFinset
  have per : ∀R : rows,∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=fieldDegree j N → 0<N → Odd N → Rough N →
      ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N))
        (later : State),
      let jp : 0<N.size := (by decide : 0<64).trans_le large
      let u:=AuxiliaryActualRootLaw.sampler N large
      let f:=base.form
      debited (j:=j) (N:=N) R.val u f (activeBad (j:=j) (N:=N) R.val jp f later)≤
        factor N*(seed N+sqrt (LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) R.val u f later)) := by
    intro R
    have proofs := restRows j R.val (List.mem_toFinset.mp R.property)
    exact LateAuxiliaryRowDebit.internal rh grh late proofs.1 proofs.2
  filter_upwards [eventually_all.mpr per,LateAuxiliaryRowDebit.source rh grh late (firstInTable j) rfl,
    LateAuxiliaryExecutedSchedule.widths late,price L Cp,geometry] with N byRow src w p g
  intro nz n t deg pos odd rough pp above below B₂ irr mon bd base large env jp u f
  let T:=(rest j)
  have K1 : 1≤factor N := one_le_pow₀ (n := _) g.1
  have S0 : 0≤seed N := rpow_nonneg (zero_le_one.trans g.1) _
  have geo (R : Row) (Rtab : R∈table j) : baseCut j N≤childAt j R N ∧ childAt j R N≤parentAt j R N :=
    ⟨(w R Rtab).2.2.2.1,(w R Rtab).2.2.2.2.le⟩
  have data (R : Row) (later : State)
      (membership : R∈T) :
    debited (j:=j) (N:=N) R u f (activeBad (j:=j) (N:=N) R jp f later)≤factor N*(seed N+sqrt (LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) R u f later)) :=
    byRow ⟨R,List.mem_toFinset.mpr membership⟩ n deg pos odd rough B₂ irr mon bd base large env later
  have h : across (j:=j) u f jp T≤majorant N L := by
    -- All measures are on the unchanged field. The proof restricts row membership
    -- to suffixes of the actual tail list.
    exact allDepth u f jp L geo
      (fun R Rtab Rint later=>by
        have inTail : R∈T := by
          rcases List.mem_cons.mp Rtab with eq|hR
          · have h : (first j).source=false := eq ▸ Rint
            nomatch h
          · exact hR
        exact data R later inTail)
      (fun k hk=>(p k hk).1) K1 S0 T le_rfl (restRows j) (fromLinks (first j) T (links late))
  have z := src n t deg pos odd rough pp above (below.trans (firstCap j N).symm.le) B₂ irr mon bd base large env
    (status j N f jp T)
  change tapeMean u (fieldHeight j N) (n+2) _≤factor N*(seed N+
    sqrt (LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) (first j) u f (status j N f jp T))) at z
  have exactCap : LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) (first j) u f (status j N f jp T)=
      across (j:=j) u f jp T := by
    rw [←childEq,capMatch N (links late)]
    rfl
  rw [exactCap] at z
  apply z.trans
  have upper := mul_le_mul_of_nonneg_left (add_le_add_right (sqrt_le_sqrt h) (seed N)) (zero_le_one.trans K1)
  have b : 0≤seed N+sqrt (majorant N L) := add_nonneg S0 (sqrt_nonneg _)
  refine upper.trans (le_trans ?_ ((p L le_rfl).2))
  change _≤(2*factor N)*(seed N+sqrt (majorant N L))
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans K1) (by norm_num)) b

end LateAuxiliarySourceSupply
set_option linter.hashCommand false in
#print axioms LateAuxiliarySourceSupply.source
