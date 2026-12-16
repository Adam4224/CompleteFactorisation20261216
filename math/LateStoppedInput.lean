module

public import LateStoppedFactorRate
public import LateOriginalInputRate

@[expose] public section

/-! Astra 6.2. Original stopped rational proposal packets, private rows
and the analytic success envelope on every admissible rough input. -/
noncomputable section
namespace LateStoppedInput
open Filter Real IntegerInputScales FifthWindowCase
open MainPrivateGenusLimit (Rough)
open LateInputSeeds (Instance)
open scoped Classical Topology
set_option maxHeartbeats 7300000
set_option maxRecDepth 25000

def chance {k N : ℕ} (i : Instance k N)
    (w : ∀j : NativeMixedLedger.FieldSlot (i.u*i.v).size,
      NativeMixedPrepared.Family.width (N:=i.u*i.v) j≤LateUniformProbeFamily.width (i.u*i.v)) : ℝ :=
  letI:=i.hu
  letI:=i.hv
  letI:=i.nz
  LateStoppedFactorRate.probability i.main i.aux i.large (by have h:=i.large;omega)
    i.env i.pool w (fun p=>decide p.Prime)

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c)
    (models : FastEllipticPublished.PublishedTriples c) (probePos : 0<cProbe)
    (source : PhysicalProbeSourceLaw.Sources cProbe) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,1<N → N.Coprime 6 → Odd N → Rough N → ¬N.Prime →
    (¬∃b e : ℕ,1<b ∧ 1<e ∧ b^e=N) →
    Nonempty (Instance k N) ∧ ∀i : Instance k N,∃w,exp (-(η*H N))≤chance i w := by
  filter_upwards [LateOriginalInputRate.actual late rh grh lpp cp models probePos source (η/2) (half_pos ηp),
    LatePacketSurvival.original late rh,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log 2/(η/2))]
    with N check survive room
  intro gt cop odd rough composite power
  obtain ⟨existsI,conditional⟩:=check gt cop odd rough composite power
  refine ⟨existsI,?_⟩
  intro i
  obtain ⟨w,floor⟩:=conditional i
  refine ⟨w,?_⟩
  have live : 1/2≤LatePacketSurvival.survival k (i.u*i.v):=i.prod.symm ▸ survive.2
  letI:=i.hu
  letI:=i.hv
  letI:=i.nz
  have attached:=LateStoppedFactorRate.attached i.main i.aux i.large (by have h:=i.large;omega)
    i.env i.pool w (fun p=>decide p.Prime) (fun _=>decide_eq_true_iff)
  have price : 2≤exp ((η/2)*H N):=by
    have a:=(div_le_iff₀ (half_pos ηp)).mp room
    exact (exp_log (by norm_num : (0:ℝ)<2)).symm.le.trans (exp_le_exp.mpr (by linarith only [a]))
  have b : exp (-((η/2)*H N))≤1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) price
  have g:=mul_le_mul (b.trans live) floor (exp_pos _).le ((by norm_num : (0:ℝ)≤1/2).trans live)
  rw [←exp_add,show -((η/2)*H N) + -((η/2)*H N) = -(η*H N) by ring] at g
  exact g.trans attached
end LateStoppedInput
set_option linter.hashCommand false in
#print axioms LateStoppedInput.actual
