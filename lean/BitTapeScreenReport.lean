module

public import BitTapeScreenReportForest
public import BitTapeScreenReportClient
public import BitTapePrivateGenusRate

@[expose] public section

/-! A single physical fair reader for both public and private trial reports.
Genus and elliptic walks are scheduled at their own scales. -/
noncomputable section
namespace BitTape.ScreenReport
open BitXCode (T num)
open TreeIO (width state)
open BitYFeasible (Small)
open BitTape.Elliptic (pair_small num_small)
open Private.Genus (node_bound node_exec cfg node)
open BitYPrivate (genusScale genus_scale_quote)
open LateInternalGatePrices (genus)
open FifthPrintedGateWiring (Report)
set_option maxHeartbeats 1200000
set_option maxRecDepth 1800

def gCfg (x : Job) := cfg x.base x.L
def gLocal (x : Job) := (x.base.size+x.L.size+x.cap.size+x.cap.size+2)^node_bound.choose
def gWeight (x : Job) := gLocal x * (7*x.L)+1
def gBound (x : Job) := gWeight x * (genus x.base+1)

theorem g_poly : Small size gWeight := by
  have s := Small.const (w:=size)
  have a : Small size (fun x => x.cap.size) := Small.scale.mono fun _ => by unfold size;omega
  have b : Small size (fun x => x.base.size) := Small.scale.mono fun _ => by unfold size;omega
  have l : Small size Job.L := Small.scale.mono fun _ => by unfold size;omega
  have k : Small size gLocal := ((((b.add l.bits).add a).add a).add (s 2)).pow _
  exact (k.mul ((s 7).mul l)).add (s 1)

theorem g_cfg_small : Small size (fun x => width (gCfg x)) := by
  have b : Small size (fun x => x.base.size) := Small.scale.mono fun _ => by unfold size;omega
  have l : Small size Job.L := Small.scale.mono fun _ => by unfold size;omega
  exact pair_small (num_small b) (num_small l.bits)

def genusProgram := Private.Forest.program true node
theorem policy_genus (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (x : Job) (live : 0<x.L) :
    Private.Forest.Admits node (gCfg x)
      (fun a p => SmallFactorStreamedWalk.node rh grh a x.base x.L p) x.cap x.cap (gBound x) := by
  intro h a pos hh ha w o t e
  obtain ⟨u,r,s⟩ := node_exec rh grh x.base x.L h a pos e
  refine ⟨u,r,s.mono ?_⟩
  have bound := node_bound.choose_spec x.base x.L h a x.cap hh ha
  apply bound.trans
  have factor := genus_scale_quote x.base x.L live
  have le : genusScale x.base x.L ≤ (7*x.L)*genus x.base :=
    factor.trans_eq (by rw [Nat.mul_comm (genus x.base),Nat.mul_assoc])
  apply (Nat.mul_le_mul_left (gLocal x) le).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)

theorem genus_exists : ∃ g : ℕ, GenusLaw genusProgram g := by
  obtain ⟨g,poly⟩ := Traversal.uniform true g_cfg_small g_poly
  refine ⟨g,?_⟩
  intro rh grh x live pos fit w t z hit
  rw [← Private.Forest.genus_walk] at hit
  have h : 1≤gBound x := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨u,e,r⟩ := Private.Forest.exec (policy_genus rh grh x live) h le_rfl fit pos hit
  exact ⟨u,e,r.mono (poly x x.a fit (genus x.base+1) (Nat.succ_pos _))⟩

def gate := gateWith genusProgram fastProgram
def degree := (gate_poly genus_exists.choose fast_exists.choose).choose
theorem gate_spec : GateSpec gate degree :=
  realize genus_exists.choose_spec fast_exists.choose_spec

def block := reportBlock gate
def exponent := (source_small degree).choose
theorem all_exec : All block exponent := solve gate_spec
theorem public_exec : Public block exponent := specialize all_exec

theorem all_paid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fast : Bool)
    (N base target a : ℕ) {w t : List Bool} {r : Report}
    (h : BitYSource.read rh grh fast N base target a w=some (r,t)) :
    ∃ u, w=u++t ∧ block.Paid (state (input fast N base target a) true) (state (output r) false)
      u (2*cost exponent fast N base target a) := by
  obtain ⟨u,e,r⟩ := all_exec rh grh fast N base target a h
  exact ⟨u,e,r.paid⟩

theorem public_paid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee N y a : ℕ)
    {w t : List Bool} {r : Report}
    (h : (BitAuxiliaryPaidReport.report rh grh fee N y a w).2=some (r,t)) :
    ∃ u, w=u++t ∧ block.Paid (state (input false N 0 y a) true) (state (output r) false)
      u (2*publicFee exponent N y a) := by
  obtain ⟨u,e,r⟩ := public_exec rh grh fee N y a h
  exact ⟨u,e,r.paid⟩

end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.public_paid
#print axioms BitTape.ScreenReport.all_paid
