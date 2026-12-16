module

public import LateOriginalFactorRate
public import LateInputSeeds

@[expose] public section

/-! Astra 6.2. For each admissible fixed late index the original
finite probability on every fully preprocessed rough input is
subexponentially large. The actual seed searches have witnesses. -/
noncomputable section
namespace LateOriginalInputRate
open Filter Real IntegerInputScales FifthWindowCase
open MainPrivateGenusLimit (Rough squareMapCard)
open LateInputSeeds (Instance)
open scoped Topology Classical
set_option maxRecDepth 25000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 6500

def chance {k N : ℕ} (i : Instance k N)
    (w : ∀j : NativeMixedLedger.FieldSlot (i.u*i.v).size,
      NativeMixedPrepared.Family.width (N:=i.u*i.v) j≤LateUniformProbeFamily.width (i.u*i.v)) : ℝ :=
  letI:=i.hu
  letI:=i.hv
  letI:=i.nz
  LateOriginalFactorRate.mass i.main i.aux i.large (by have h:=i.large;omega) i.env i.pool w

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c)
    (models : FastEllipticPublished.PublishedTriples c) (probePos : 0<cProbe)
    (source : PhysicalProbeSourceLaw.Sources cProbe) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,1<N → N.Coprime 6 → Odd N → Rough N → ¬N.Prime →
    (¬∃b e : ℕ,1<b ∧ 1<e ∧ b^e=N) →
    Nonempty (Instance k N) ∧ ∀i : Instance k N,∃w,exp (-(η*H N))≤chance i w := by
  filter_upwards [LateInputSeeds.live late rh,LateOriginalFactorRate.original late rh grh lpp cp models probePos source,
    MainPrivateGenusLimit.eventualCap (half_pos ηp),FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log 5/(η/2))]
    with N live rate cap room
  intro gt cop odd rough comp pow
  refine ⟨live gt cop odd comp pow,?_⟩
  rintro ⟨u,v,e,gu,gv,nz,split,n,m,dn,dm,S,T,found,auxFound,large,env,pool⟩
  subst N
  letI:=gu
  letI:=gv
  letI:=nz
  obtain ⟨w,mass⟩:=rate odd rough u v rfl split n m dn dm S T large (by omega) env pool
  refine ⟨w,?_⟩
  let K:ℝ:=squareMapCard (u*v)
  have kp : 0<K:=Nat.cast_pos.mpr (MainPrivateGenusLimit.squareMapCard_positive (by omega))
  have price : 5≤exp ((η/2)*H (u*v)):=by
    have a:=(div_le_iff₀ (half_pos ηp)).mp room
    exact (exp_log (by norm_num : (0:ℝ)<5)).symm.le.trans (exp_le_exp.mpr (by linarith only [a]))
  have paid:=mul_le_mul price (cap rough) kp.le (exp_pos _).le
  rw [←exp_add,show η/2*H (u*v)+η/2*H (u*v)=η*H (u*v) by ring] at paid
  rw [exp_neg,←one_div]
  exact (one_div_le_one_div_of_le (mul_pos (by norm_num) kp) paid).trans mass
end LateOriginalInputRate
set_option linter.hashCommand false in
#print axioms LateOriginalInputRate.actual
