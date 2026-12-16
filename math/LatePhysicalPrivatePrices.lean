module

public import LateSlotPrices
public import LatePrivateRowTrace
public import LatePrivatePhysicalSearch
public import LatePrivatePhysicalWord

@[expose] public section

/-! Astra 6.2. Specialize the addressed five-screen table to the recursively
executed factor list on the same accepted limiting field. -/
noncomputable section
namespace LatePhysicalPrivatePrices
open Filter Finset FifthIncoming FifthWindowCase FifthIncomingPublic
open FifthIncomingNormalization (M)
open LatePrivatePhysicalSearch (run Addresses)
open LateMainSourceNativeSearch (bad)
open LatePrivateSourceCoverage (mask)
open LateAddressedSlots (Source)
open LatePrivateRowTrace (engine)
open LateSlotPrices (Prices defectAt)
open MainPrivateGenusLimit (Rough)
open MainInternalDepthFirst (budgetScale)
open MainPrivateScreenReports (State launchable)
open NativeLateMainJointLaw (Tape law accepted)
open OriginalFieldLaw FiniteExpectation
open PrivateAddressedSlotPrices (sourceRisk)
open PrivateVirtualUniform
open PrivateWindowMinimum (represented)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open scoped Topology Classical
set_option maxHeartbeats 10500000
set_option maxRecDepth 28000
set_option synthInstance.maxSize 4096

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(n : ℕ),n+2=mainDegree N → ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(F : BaseFamily N n (M N) G) (large : 64≤N.size) (env : 0<envSize (M N)) (z : Tape),
    z∈(law k N (M N) (n+2) large env).support → accepted (N:=N) F.form z →
    ∀ fieldBad : ℤ, Prices k (engine k N n z.1.1 z.1.2 (F.form z.1.1 z.1.2) z.2 fieldBad)
      (represented (mask (k:=k) true large F.form (bad (k:=k) large F.form) z)) := by
  filter_upwards [LateSlotPrices.fromReports late rh lpp cp models,
    LatePrivatePhysicalSearch.completed late rh grh lpp cp models,LatePrivatePhysicalWord.actual late,
    eventually_ge_atTop (4:ℕ)] with N reports completed returned four
  intro nz odd rough n degree G irr mon gd F large env z hz ac fieldBad
  let X:=engine k N n z.1.1 z.1.2 (F.form z.1.1 z.1.2) z.2 fieldBad
  apply reports
  intro a ha s ready
  let T:=Addresses k N z.1.1 z.1.2 s.factors
  have fits : a.a≤N := by
    by_contra! h
    nlinarith only [a.leading_square_bound,Nat.mul_le_mul four (Nat.le_refl N),Nat.mul_self_lt_mul_self h]
  have bound:=completed odd rough n degree irr mon gd F large env z hz ac a ha s ready fits fieldBad
  rw [LatePrivatePhysicalSearch.runMatches] at bound
  let out:=run k N n z.1.1 z.1.2 (F.form z.1.1 z.1.2) z.2 fieldBad s.factors
  let failed:=fun t : T=>(out t).failedFlag=true
  let E := (univ : Finset T).filter failed
  have price : budgetScale N*E.card≤N.size*Fintype.card T := bound
  have per (t : T) (h : defectAt X s t) : failed t := by
    change PrivateCheckedPhysicalRow.defect N z.1.1 z.1.2 a.a s.factors (LatePrivatePhysicalSearch.physicalRun k N n z.1.1 z.1.2 (F.form z.1.1 z.1.2) z.2 fieldBad s.factors t) at h
    rw [LatePrivatePhysicalSearch.runMatches] at h
    change PrivateCheckedPhysicalRow.defect N z.1.1 z.1.2 a.a s.factors (out t) at h
    cases eq : out t with
    | failed => simp only [failed,eq,MainInternalChildLoop.Outcome.failedFlag]
    | factor d ok => simp only [eq,PrivateCheckedPhysicalRow.defect] at h
    | row w =>
      have good:=returned rough n F large env z hz ac a.a s ready fieldBad t w eq
      simp only [eq,PrivateCheckedPhysicalRow.defect] at h
      exact False.elim (h ⟨good.1,good.2.1,good.2.2.1⟩)
  apply (prob_mono per).trans
  apply prob_le_card_data failed E
  · intro t
    simp only [E,mem_filter,mem_univ,true_and]
  · unfold sourceRisk
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α:=T))) (by positivity)).mpr
    rw [one_mul,mul_comm]
    have p' : (16*2^N.size)*E.card≤Fintype.card T := by
      unfold budgetScale at price
      have e : ((16*2^N.size)*E.card)*(N.size+1)≤Fintype.card T*(N.size+1) := by
        calc
          _ = (16*2^N.size*(N.size+1))*E.card := by ring
          _ ≤ N.size*Fintype.card T := price
          _ ≤ Fintype.card T*(N.size+1) := by rw [Nat.mul_comm];gcongr;omega
      exact le_of_mul_le_mul_right e (Nat.succ_pos _)
    exact_mod_cast p'

end LatePhysicalPrivatePrices
set_option linter.hashCommand false in
#print axioms LatePhysicalPrivatePrices.actual
