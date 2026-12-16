module

public import BitTapeScreenReportRun
public import BitTapePrivateForest
import all BitYPrivateGateRate

@[expose] public section

/-! A single polynomial for the dispatcher and serialization costs.
Only the supplied node is charged at the larger trial scale. -/
noncomputable section
namespace BitTape.ScreenReport
open BitXCode (T num smallTree)
open BitYFeasible
open BitYPrivate
open TreeIO (width state)
open BitTape.Elliptic (cubic_small pair_small num_small)
open BitCantorPaidTreeBound (potential)
open private small_potential from BitYPrivateGateRate
open LateInternalGatePrices (elliptic genus)
open NativeLiteralPrimeTest (test)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace Traversal
open Private.Forest

private theorem mul_bound (u q t r p : ℕ) (h : 0<q) :
    t*(p+u*q+50)+r+2 ≤ (t*(p+u+50)+r+2)*q := by
  have x := Nat.le_mul_of_pos_right (t*p+50*t+r+2) h
  nlinarith

theorem charge (skip : Bool) (c : T) (A u a q : ℕ) (h : 0<q) :
    price skip c A A (u*q) a ≤ price skip c A A u a * q :=
  mul_bound u q _ _ _ h

theorem polynomial {S : Type} {w A a u : S → ℕ} {cfg : S → T} (skip : Bool)
    (hA : Small w (fun s => (A s).size)) (ha : Small w (fun s => (a s).size))
    (hc : Small w (fun s => width (cfg s))) (hu : Small w u) :
    Small w (fun s => price skip (cfg s) (A s) (A s) (u s) (a s)) := by
  have c := Small.const (w:=w)
  have p := small_potential ha
  have k := (c 100).mul ((hA.add hA).add (c 1))
  have m := (hc.add (c 1)).add (k.mul (p.add (c 1)))
  have get := ((c 100).mul hA).add (c 1000)
  have r := hA.mul (((c 159).mul hA).add (c 192))
  have j := (c 100).mul hA
  have q := ((((r.add j).add j).add (c 700)).add (c 400)).add (c 1000)
  have wind := ((((c 200).mul m).add get).add q).add (c 300)
  have lap := (((((c 13).mul m).add (cubic_small (prepareCode skip) wind)).add
    (cubic_small commitCode wind)).add hu).add (c 50)
  have start := cubic_small bootCode (((c 80).mul m).add (c 80))
  exact (((((c 3).mul p).add (c 1)).mul lap).add start).add (c 2)

structure Case where
  x : Job
  a : ℕ
  bound : a≤x.cap

theorem uniform {c : Job → T} {u : Job → ℕ} (skip : Bool)
    (hc : Small size (fun x => width (c x))) (hu : Small size u) :
    ∃ d : ℕ, ∀ x : Job, ∀ a ≤ x.cap, ∀ q : ℕ, 0<q →
      price skip (c x) x.cap x.cap (u x*q) a ≤ (size x+2)^d*q := by
  have H : Small size (fun x => x.cap.size) :=
    Small.scale.mono (fun x => by unfold size;omega)
  have sub : Small (fun s : Case => size s.x) (fun s => s.a.size) :=
    (H.pull Case.x).mono (fun s => Nat.size_le_size s.bound)
  obtain ⟨d,p⟩ := polynomial skip (H.pull Case.x) sub (hc.pull Case.x) (hu.pull Case.x)
  exact ⟨d,fun x a le q h => (charge skip (c x) x.cap (u x) a q h).trans
    (Nat.mul_le_mul_right q (p ⟨x,a,le⟩))⟩

end Traversal

def fastCfg (x : Job) := Elliptic.cfg x.B x.target x.L
def fLocal (x : Job) := (x.B+x.target.size+x.L.size+x.cap.size+x.cap.size+2)^Elliptic.node_bound.choose
def fWeight (x : Job) :=
  fLocal x * (4*((x.cap.size+x.target.size+1)^2*x.L)) + 1
def fBound (x : Job) := fWeight x * (elliptic x.target+1)

theorem f_poly : Small size fWeight := by
  have s := Small.const (w:=size)
  have a : Small size (fun x => x.cap.size) := Small.scale.mono fun _ => by unfold size;omega
  have b : Small size Job.B := Small.scale.mono fun _ => by unfold size;omega
  have y : Small size (fun x => x.target.size) := Small.scale.mono fun _ => by unfold size;omega
  have l : Small size Job.L := Small.scale.mono fun _ => by unfold size;omega
  have k : Small size fLocal := (((((b.add y).add l.bits).add a).add a).add (s 2)).pow _
  exact (k.mul ((s 4).mul ((((a.add y).add (s 1)).pow 2).mul l))).add (s 1)

theorem fast_cfg_small : Small size (fun x => width (fastCfg x)) := by
  have b : Small size Job.B := Small.scale.mono fun _ => by unfold size;omega
  have y : Small size (fun x => x.target.size) := Small.scale.mono fun _ => by unfold size;omega
  have l : Small size Job.L := Small.scale.mono fun _ => by unfold size;omega
  exact pair_small (num_small b.bits) (pair_small (num_small y) (num_small l.bits))

def fastProgram := Private.Forest.program false Elliptic.node

theorem policy_fast (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (x : Job) (live : 0<x.L) :
    Private.Forest.Admits Elliptic.node (fastCfg x)
      (BitScreenArithmeticCursor.nodeInput rh grh test x.B x.target x.L)
      x.cap x.cap (fBound x) := by
  intro h a pos hh ha w o t e
  obtain ⟨u,r,s⟩ := Elliptic.node_exec rh grh x.B x.target x.L h a pos e
  refine ⟨u,r,s.mono ?_⟩
  have bound := Elliptic.node_bound.choose_spec x.B x.target x.L h a x.cap hh ha
  apply bound.trans
  let y := FastArgs.mk x.cap x.target x.L x.B
  have factor := elliptic_scale_main y live
  have le : fastScale y ≤ (4*((x.cap.size+x.target.size+1)^2*x.L))*elliptic x.target :=
    factor.trans_eq (Nat.mul_assoc _ _ _).symm
  apply (Nat.mul_le_mul_left (fLocal x) le).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)

theorem fast_exists : ∃ f : ℕ, FastLaw fastProgram f := by
  obtain ⟨f,poly⟩ := Traversal.uniform false fast_cfg_small f_poly
  refine ⟨f,?_⟩
  intro rh grh x live a pos fit w t z hit
  rw [← Private.Forest.elliptic_walk] at hit
  have h : 1≤fBound x := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨u,e,r⟩ := Private.Forest.exec (policy_fast rh grh x live) h le_rfl fit pos hit
  exact ⟨u,e,r.mono (poly x a fit (elliptic x.target+1) (Nat.succ_pos _))⟩

end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.fast_exists
