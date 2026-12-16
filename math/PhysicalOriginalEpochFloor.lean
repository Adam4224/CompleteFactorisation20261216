module

public import PhysicalOriginalEpochLaw

@[expose] public section

/-! Astra 6.2. On the original complete field tuple the printed loss
costs at most one eighth. Integrate any nonnegative payoff with
a uniform local lower bound on all successful setup branches. -/
noncomputable section
namespace PhysicalOriginalEpochFloor
open Filter Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open FifthIncoming FifthIncomingPublic AuxiliaryPrintedProfile AuxiliaryPrintedScales
open OriginalPhysicalSetupSelected (Seeds)
open OriginalAuxiliaryPool OriginalPhysicalSetupPool PhysicalOriginalEpochLaw
open PhysicalReturnedMain PhysicalReturnedSlots MainPrivateGenusLimit
open PrivateVirtualUniform (indicator)
open scoped Classical Topology

theorem small : ∀ᶠ N : ℕ in atTop,2*exp (-H N)+(D N)^(-2*B N)+1/16≤1/8 := by
  filter_upwards [Dtop.eventually_ge_atTop 64, timeTop.eventually_ge_atTop (log 64),
    IntegerInputScales.schedule 1] with N db hb pars
  have e : exp (-(H N))≤(1/64:ℝ) := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((exp_log (by norm_num : (0:ℝ)<64)).symm.le.trans (exp_le_exp.mpr hb))
  have s : (D N)^(-2*B N)≤(D N)^(-(1:ℝ)) := by
    apply rpow_le_rpow_of_exponent_le (by linarith only [db])
    linarith only [pars.2.2.2.2.1]
  have v : (D N)^(-(1:ℝ))≤(1/64:ℝ) := by
    rw [rpow_neg (by linarith only [db]),rpow_one,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) db
  linarith only [e,s,v]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N] [Nontrivial (ZMod N)], Odd N → Rough N →
    ∀n m : ℕ,∀(dn : n+2=mainDegree N),(m+2=ActualFieldDegree.degree d N) →
    ∀(S : Seeds N n m)(large : 64≤N.size)(sp : 0<ShortScorePhysicalWidth.sigma N)
      (u : ℝ),0≤u → ∀pay : FieldDraw→List FieldDraw→ℝ,
    (∀a,mainSupport N n a → ∀as,as.length=N.size → (∀x∈as,auxSupport N m x) →
      0≤pay a as ∧ (¬PhysicalFieldsSupply.loss S dn (Nat.pos_of_ne_zero (NeZero.ne N)) a as → u≤pay a as)) →
    u*(7/8)≤J (n:=n) (m:=m) large sp pay := by
  have htop := AuxiliaryFieldGeometry.heightTop d constants.1
  filter_upwards [PhysicalFieldsSupply.original rh grh,small,FifthIncomingPooledBudget.parentDenominatorLower rh,
    htop.eventually_ge_atTop 32,htop.eventually AuxiliaryFieldGeometry.priceSmall] with N setup hsmall mains big price
  intro ne nontrivial odd rough n m dn dm S large sp u up pay lower
  let pos:=Nat.pos_of_ne_zero (NeZero.ne N)
  have env : 0<envSize (height d N) := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le big)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le big))))).trans_le
        (envLower rh big price)
  have loss := (setup odd rough n m dn dm S large sp).trans hsmall
  have result := integrated (S:=S) large sp dn pos mains.2.2.1 env u (1/8) up pay loss
  rw [show (7/8:ℝ)=1-1/8 by norm_num]
  apply result
  intro a ha as len supp
  obtain ⟨nonneg,good⟩:=lower a ha as len supp
  by_cases h : PhysicalFieldsSupply.loss S dn pos a as
  · simpa only [indicator,if_pos h,mul_one] using (le_add_of_nonneg_left nonneg : u≤pay a as+u)
  · simpa only [indicator,if_neg h,mul_zero,add_zero] using good h

theorem supply (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N] [Nontrivial (ZMod N)], Odd N → Rough N →
    ∀n m : ℕ,∀(dn : n+2=mainDegree N),(m+2=ActualFieldDegree.degree d N) →
    ∀(S : Seeds N n m)(large : 64≤N.size)(sp : 0<ShortScorePhysicalWidth.sigma N),
    (7/8:ℝ)≤J (n:=n) (m:=m) large sp (fun a as=>indicator (¬PhysicalFieldsSupply.loss S dn
      (Nat.pos_of_ne_zero (NeZero.ne N)) a as)) := by
  filter_upwards [original rh grh] with N h
  intro ne nontrivial odd rough n m dn dm S large sp
  simpa only [one_mul] using h odd rough n m dn dm S large sp 1 zero_le_one _ (fun a _ as _ _=>
    ⟨PrivateVirtualUniform.indicator_nonneg _,fun no=>by simp only [indicator,if_pos no,le_refl]⟩)
end PhysicalOriginalEpochFloor
#print axioms PhysicalOriginalEpochFloor.supply
