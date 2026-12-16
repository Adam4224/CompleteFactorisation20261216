module

public import LateAuxiliaryWeightedProjection
public import LateAuxiliaryMarkNormalization
public import LateAuxiliaryOwnCentre
public import AuxiliaryFieldAllowance

@[expose] public section

/-! Astra 6.2. Keep the original rational lower-tail debit divided by
the actual reference population at every late auxiliary level. -/
noncomputable section
namespace LateAuxiliaryDeficientFibre
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryLinks
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliaryFieldGeometry
open FifthOwnRationalPopulation (envLower primePrice timeTop tops)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7400000
set_option maxRecDepth 19000

theorem prospective (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      let M := fieldHeight j N
      let V := widthAt j r N
      let y := baseCut j N
      let m := reference j r N q p
      avg q M (AuxiliaryActualRationalLaw.failures q p y M V)≤
        16*(exp ((reserve j/2)*H N)/m) := by
  obtain ⟨C,C0,integrate⟩ := AuxiliaryTaggedEnergy.integrated grh
  obtain ⟨bp,dp,_⟩ := scalePos late r
  let ε := reserve j/2
  have ep : 0<ε := half_pos (LateAuxiliaryRows.reservePos j)
  have wp := (bp.trans_le (LateAuxiliaryRows.all late r row).childLower).trans
    (LateAuxiliaryRows.all late r row).room
  have md : 0<mainD := by norm_num [mainD]
  let ht := AuxiliaryFieldGeometry.heightTop (du j) dp
  have above := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [LateAuxiliaryWeightedSieve.overhead (du j) r.width 1 ε dp wp zero_lt_one ep,
    ht.eventually_ge_atTop 32,ht.eventually AuxiliaryFieldGeometry.priceSmall,above.eventually_ge_atTop (8*C),
    alphabetPower (du j) mainD 2048 (1/8) dp md (by norm_num) (by norm_num),
    alphabetPower (du j) (du j) r.width (1/8) dp dp wp (by norm_num),
    LateAuxiliaryWeightedSieve.space (du j) mainD (base j) dp md bp,
    LateAuxiliaryWeightedSieve.space (du j) (du j) r.width dp dp wp,
    modulusBelowField late,requestCaps late row,LateAuxiliaryWeightedProjection.mLower rh late row,
    timeTop.eventually_ge_atTop (3/reserve j)] with N poly M32 Mprice Csmall qsmall vsmall yfit Vfit
      mods caps count Hgreat
  intro q p inst pp pq kind req M V y m
  have qp := NeZero.pos q
  have Mp : 0<M := (by decide : 0<32).trans_le M32
  have vp : 0<V := Nat.pow_pos (by decide)
  have floor := count q p pp kind req
  have m0 : 0<m := (exp_pos _).trans_le floor
  have H0 : 0≤H N := (div_nonneg (by norm_num) (LateAuxiliaryRows.reservePos j).le).trans Hgreat
  have M4 : 4≤m := by
    have t := (div_le_iff₀ (LateAuxiliaryRows.reservePos j)).mp Hgreat
    exact (by linarith only [t,add_one_le_exp (reserve j*H N)] : 4≤exp (reserve j*H N)).trans floor
  have env : 0<envSize M := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr Mp : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (envLower rh M32 Mprice)
  obtain ⟨_,qc,pc⟩ := caps q p qp pp req
  change 4*alphabet mainD 2048 N<M at mods
  have fit : max (max p q) (max y V)≤3*M/4 := by
    rw [max_le_iff,max_le_iff,max_le_iff]
    refine ⟨⟨pc.trans ?_,qc.trans ?_⟩,yfit.2,Vfit.2⟩ <;> omega
  have allow (Q : ℕ) (hQ : Q∈fieldPrimes M) :
      OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1)
        (AuxiliaryTaggedPopulation.keptDen V q p)≤1 :=
    AuxiliaryFieldAllowance.finite C0 M32 qp vp hQ Csmall ((Nat.cast_le.mpr qc).trans qsmall) vsmall
  let κ := exp (ε*H N)/m
  have k1 : κ≤1 := (div_le_one m0).mpr
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by dsimp only [ε];linarith only [(LateAuxiliaryRows.reservePos j).le] : ε≤reserve j) H0)).trans floor)
  have energy := AuxiliaryTaggedBudget.finite (p:=p) (y:=y) rh qp M32 Mprice Vfit.1
  have paid : AuxiliaryTaggedEnergy.price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q)≤κ*m^2 := by
    have pol := poly p
    rw [one_mul] at pol
    refine energy.trans ((mul_le_mul_of_nonneg_right pol m0.le).trans_eq ?_)
    dsimp only [κ]
    field_simp [m0.ne'] <;> ring
  have k := kind.imp_right And.left
  exact (AuxiliaryActualRationalLaw.finite k pq M32 env k1 M4 allow
    (integrate q p y M V Mp pp k pq fit) paid).1

theorem marked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=fieldDegree j N →
      0<p → p.Coprime q → baseCut j N≤q → requests j r N q p →
      ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let M := fieldHeight j N
      let V := widthAt j r N
      let y := baseCut j N
      let u := AuxiliaryActualRootLaw.sampler N large
      let mass := markedMean u M f (fun _ _ (_ : ZMod q) _=>1)
      markedMean u M f (fun Q a (s : ZMod q) _=>AuxiliaryActualRationalLaw.failures q p y M V Q (a,s))/mass≤
        384*(exp ((reserve j/2)*H N)/reference j r N q p) := by
  filter_upwards [prospective rh grh late row,LateAuxiliaryMarkNormalization.original rh late,requestCaps late row]
    with N bound mark caps
  intro n q p inst deg pp pq yq req large f M V y u mass
  have qc := (caps q p inst.out.pos pp req).2.1
  have h := bound q p pp pq (Or.inr ⟨inst.out,yq⟩) req
  have g := (mark n q deg yq qc large f).2.2
    (AuxiliaryActualRationalLaw.failures q p y M V) (fun Q _ t _=>by unfold AuxiliaryActualRationalLaw.failures;split <;> norm_num)
  exact g.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring))

theorem unmarked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀p : ℕ,0<p → requests j r N 1 p →
      let M := fieldHeight j N
      let V := widthAt j r N
      let y := baseCut j N
      originalMean M (fun Q a=>AuxiliaryActualRationalLaw.failures 1 p y M V Q (a,0))≤
        16*(exp ((reserve j/2)*H N)/reference j r N 1 p) := by
  filter_upwards [prospective rh grh late row] with N raw
  intro p pp req M V y
  let F := fun Q a=>AuxiliaryActualRationalLaw.failures 1 p y M V Q (a,0)
  have z := raw 1 p pp (Nat.coprime_one_right p) (Or.inl rfl) req
  have e : AuxiliaryActualRationalLaw.failures 1 p y M V=(fun Q t=>F Q t.1) := by
    funext Q t
    change _=AuxiliaryActualRationalLaw.failures 1 p y M V Q (t.1,0)
    rw [←show t.2=0 from Subsingleton.elim _ _,Prod.eta]
  change avg 1 M (AuxiliaryActualRationalLaw.failures 1 p y M V)≤_ at z
  rw [e,LateAuxiliaryOwnCentre.singleton M F] at z
  exact z

end LateAuxiliaryDeficientFibre
#print axioms LateAuxiliaryDeficientFibre.prospective
#print axioms LateAuxiliaryDeficientFibre.marked
#print axioms LateAuxiliaryDeficientFibre.unmarked
