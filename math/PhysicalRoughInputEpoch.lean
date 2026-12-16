module

public import PhysicalBoundedProbeEpoch

@[expose] public section

/-! Astra 6.2. Nonvacuous original-field success on every preprocessed
rough input of the printed schedule. The block split is an analysis
witness, and the binary seeds are returned by the deterministic searches. -/
noncomputable section
namespace PhysicalRoughInputEpoch
open Filter Real IntegerInputScales FifthWindowCase MainPrivateGenusLimit
open AuxiliaryPrintedProfile AuxiliaryPrintedScales ActualFieldDegree
open FifthIncomingNormalization (M)
open OriginalPhysicalSetupSelected PhysicalOriginalFactorMass PhysicalProbeSourceLaw
open scoped Classical Topology
set_option maxHeartbeats 4300000
set_option maxRecDepth 19000

structure Instance (N : ℕ) where
  u : ℕ
  v : ℕ
  prod : u*v=N
  hp : Fact (2<u)
  hq : Fact (2<v)
  nz : NeZero (u*v)
  cop : u.Coprime (3*v)
  n : ℕ
  m : ℕ
  dn : n+2=mainDegree (u*v)
  dm : m+2=degree d (u*v)
  seeds : Seeds (u*v) n m
  large : 64≤(u*v).size
  noise : 0<ShortScorePhysicalWidth.sigma (u*v)

def probability {N : ℕ} (i : Instance N) (reserve : ℚ) : ℝ :=
  letI:=i.hp
  letI:=i.hq
  letI:=i.nz
  PhysicalOriginalEpochLaw.J (n:=i.n) (m:=i.m) i.large i.noise
    (pay i.seeds i.dn i.dm reserve PhysicalBoundedProbeEpoch.sampler)

theorem live : ∀ᶠ N : ℕ in atTop,1<N → N.Coprime 6 → Odd N → ¬N.Prime →
    (¬∃b e : ℕ,1<b ∧ 1<e ∧ b^e=N) → Nonempty (Instance N) := by
  filter_upwards [FifthOwnRationalPopulation.fieldAndWidthTop.1.eventually_ge_atTop 4,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 4,
    FifthOwnSeparated.coefficientPrices] with N hM hm prices
  intro gt cop odd comp pow
  obtain ⟨u,v,eq,up,vp,uv⟩:=KalaiAdaptiveTranscript.split_after_preprocessing N gt cop comp pow
  subst N
  let n:=mainDegree (u*v)-2
  let m:=degree d (u*v)-2
  have dn : n+2=mainDegree (u*v):=Nat.sub_add_cancel ((by decide : 2≤3).trans (rounding _).2.1)
  have dm : m+2=degree d (u*v):=Nat.sub_add_cancel ((by decide : 2≤3).trans (rounding _).2.1)
  obtain ⟨s⟩:=OriginalPhysicalSetupSelected.seeds (u*v) n m odd hM hm
  exact ⟨⟨u,v,rfl,⟨up⟩,⟨vp⟩,⟨by omega⟩,uv,n,m,dn,dm,s,prices.1,prices.2.2.1⟩⟩

theorem success (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct : ℝ} (tp : 0<ct)
    (lenstra : FastEllipticTargetOnly.TargetTriples ct) {c : ℝ} (cpos : 0<c) (source : Sources c)
    (reserve : ℚ) (rp : 0<reserve) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,1<N → N.Coprime 6 → Odd N → Rough N → ¬N.Prime →
    (¬∃b e : ℕ,1<b ∧ 1<e ∧ b^e=N) →
    Nonempty (Instance N) ∧ ∀i : Instance N,exp (-(η*H N))≤probability i reserve := by
  filter_upwards [live,PhysicalBoundedProbeEpoch.original rh grh lpp tp lenstra cpos source reserve rp,
    eventualCap (half_pos ηp),FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log 5/(η/2))]
    with N existsI mass cap room
  intro gt cop odd rough comp pow
  refine ⟨existsI gt cop odd comp pow,?_⟩
  intro ⟨u,v,eq,hu,hv,nz,split,n,m,dn,dm,S,large,noise⟩
  subst N
  letI:=hu
  letI:=hv
  letI:=nz
  have pos : 0<u*v:=by omega
  have ks:=cap rough
  have fixed:=mass odd rough u v rfl split pos comp n m S dn dm large noise
  let K:ℝ:=squareMapCard (u*v)
  have kp : 0<K:=Nat.cast_pos.mpr (squareMapCard_positive pos)
  have price : 5≤exp ((η/2)*H (u*v)):=by
    have a:=(div_le_iff₀ (half_pos ηp)).mp room
    exact (exp_log (by norm_num : (0:ℝ)<5)).symm.le.trans (exp_le_exp.mpr (by linarith only [a]))
  have paid:=mul_le_mul price ks kp.le (exp_pos _).le
  rw [←exp_add,show η/2*H (u*v)+η/2*H (u*v)=η*H (u*v) by ring] at paid
  rw [exp_neg,←one_div]
  exact (one_div_le_one_div_of_le (mul_pos (by norm_num) kp) paid).trans fixed
end PhysicalRoughInputEpoch
#print axioms PhysicalRoughInputEpoch.success
