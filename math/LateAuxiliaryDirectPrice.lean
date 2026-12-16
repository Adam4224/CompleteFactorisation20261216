module

public import AuxiliaryAdmittedAddress
public import LateAuxiliaryRealizedTail
public import LateAuxiliaryIncomingEnergy

@[expose] public section

/-! Astra 6.2. The whole-box and complete grid test and true-fibre tail
are charged jointly before anything is decided by the searches. -/
noncomputable section
namespace LateAuxiliaryDirectPrice
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryPhysicalLaw LateAuxiliaryPrimeMoments
open LateAuxiliaryRealizedTail
open FifthOwnRationalPopulation (mesh workScale scaleTop timeTop)
open OriginalMainCalibration (Mode)
open FiniteExpectation OriginalFieldLaw
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 22500

def rationalFail {j N : ℕ} (S : Setup j N) (z : PhysicalRootedLaw.Tape×ZMod S.q) : Prop :=
  AuxiliaryAddressTransport.failure N S.p (baseCut j N) (mesh N) (fieldHeight j N)
    (widthAt j S.row N) z.1.1.1 (z.1.1.2,z.2)

def fail {j N : ℕ} (S : Setup j N) (z : PhysicalRootedLaw.Tape×ZMod S.q) : Prop :=
  rationalFail S z ∨ originalFail S (.ordinary (e:=exponent j S.row N)) (1/2) z

def coefficient : ℝ := 2*(1+2*(LateAuxiliaryTailAtFibre.residualPrice+5))

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀S : Setup j N,S.row=R → S.p.Coprime S.q →
      S.binary.Monic → Irreducible S.binary → S.binary.natDegree=S.n+2 →
    PhysicalRootedLaw.count (raw S.data) (mark S.data)
      (fun z=>if fail S z then 1 else 0)≤coefficient*(D N)^(-7*B N) := by
  let ρ:=reserve j/4
  have ρp : 0<ρ := div_pos (LateAuxiliaryRows.reservePos j) (by norm_num)
  have cost := LateAuxiliaryRates.expPrice (24*18) 0 ρ (by norm_num) (by norm_num) ρp
  filter_upwards [AuxiliaryAdmittedAddress.Late.fixed rh grh late row,
    LateAuxiliaryRealizedTail.fixedPriced rh grh late row 1 zero_lt_one,
    LateAuxiliaryPhysicalPrimeMoments.rawError late 1 zero_lt_one,
    cost,scaleTop.eventually_ge_atTop (4*ρ),timeTop.eventually_ge_atTop 0,geometry] with N addr tail mr G W H0 geo
  intro S eq pc mon irr bd
  let o : Mode (parentExp j S.row N) (exponent j S.row N) 1 zero_lt_one:=.ordinary
  let T := S.data
  let P := raw T
  let R₀ := mark T
  let m := PhysicalRootedLaw.count P R₀ (fun _=>1)
  have hA := addr S eq pc mon irr bd
  have hA0 : (1:ℝ)/4≤m := hA.1
  have mp : 0<m := (by norm_num : (0:ℝ)<1/4).trans_le hA0
  let J:=PhysicalRootedLaw.rooted P R₀ mp
  have fee : 24*AuxiliaryAdmittedAddress.Late.fee j N≤(D N)^(-7*B N) := by
    have WN : (4*ρ)*H N≤workScale N := mul_le_mul_of_nonneg_right W H0
    have A := exp_le_exp.mpr (show -workScale N/4≤(-ρ)*H N by linarith only [WN])
    have B := exp_le_exp.mpr (show -(reserve j/2)*H N≤(-ρ)*H N by
      dsimp only [ρ];nlinarith only [mul_nonneg (LateAuxiliaryRows.reservePos j).le H0])
    simp only [Real.rpow_zero,mul_one] at G
    unfold AuxiliaryAdmittedAddress.Late.fee
    have cap : 24*(exp (-workScale N/4)+(16*exp (-(reserve j/2)*H N)+exp (-(reserve j/4)*H N)))≤
        24*18*exp (-ρ*H N) := by
      change 24*(exp (-workScale N/4)+(16*exp (-(reserve j/2)*H N)+exp (-ρ*H N)))≤_
      linarith only [A,B]
    exact cap.trans G
  have addrCap : J.prob (rationalFail S)≤(D N)^(-7*B N) := ((hA.2 mp).2.1).trans fee
  have tailCap : J.prob (originalFail S o.ask (1/2))≤charged N :=
    (tail S eq pc irr mon bd o).2 mp |>.1
  have union : J.prob (fail S)≤(D N)^(-7*B N)+charged N :=
    (J.union (rationalFail S) (originalFail S o.ask (1/2))).trans (add_le_add addrCap tailCap)
  have mU : m≤2 := by
    have near := (abs_le.mp (mr S)).2
    change originalMean T.height (LateAuxiliaryPhysicalPrimeMoments.Raw.normalized T)-1≤_ at near
    rw [LateAuxiliaryPhysicalPrimeMoments.Raw.rawNorm T] at near
    simp only [one_mul] at near
    have sc : 1≤T.scale := by
      unfold LateAuxiliaryRationalTape.Setup.scale
      split
      · exact le_rfl
      · rename_i q1
        have q0 := T.qp
        have z : 0<T.q-1 := by omega
        exact (one_le_div (Nat.cast_pos.mpr z)).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))
    have sm : T.scale*m≤2 := by linarith only [near,exp_le_one_iff.mpr (neg_nonpos.mpr H0)]
    exact (le_mul_of_one_le_left mp.le sc).trans sm
  let X := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>if fail S z then (1:ℝ) else 0
  have eqMean : J.prob (fail S)=PhysicalRootedLaw.count P R₀ X/m :=
    PhysicalRootedLaw.mean P R₀ mp X
  rw [eqMean] at union
  have d := (div_le_iff₀ mp).mp union
  have p0 : 0≤(D N)^(-7*B N)+charged N := by
    have d0 : 0≤(D N)^(-7*B N) := rpow_nonneg (zero_le_one.trans geo.1) _
    have charge0 : 0≤2*(LateAuxiliaryTailAtFibre.residualPrice+5) := by
      unfold LateAuxiliaryTailAtFibre.residualPrice
      positivity
    exact add_nonneg d0 (mul_nonneg charge0 d0)
  exact d.trans ((mul_le_mul_of_nonneg_left mU p0).trans_eq (by unfold charged coefficient; ring))

end LateAuxiliaryDirectPrice
set_option linter.hashCommand false in
#print axioms LateAuxiliaryDirectPrice.actual
