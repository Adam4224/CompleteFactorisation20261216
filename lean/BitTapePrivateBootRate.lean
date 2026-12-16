module

public import BitTapePrivateBootEnd
public import BitTapeSupplyBlock

@[expose] public section

/-! The input packet, the initialized counters and the sampled class
are short. Price the three physical preparations uniformly in the class,
including the branch that returns immediately. -/
noncomputable section
namespace BitTape.Private.Capture.Boot
open BitXCode (T num)
open BitYCost (Call Within)
open TreeIO (state width tape)
open BitTape.Compact (bin)
open KalaiClassLaw (Reduced)
open BitTape.Probe.Cache (Load)
open BitPublicAttempt (mainIndex auxiliaryIndex)
open BitPrivateInitializedSlot (raw caps columns)
open MainPrivateScreenScan (zeroCounts)
open PrivateCanonicalProduct (PairCode)
set_option maxHeartbeats 780000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 120000
set_option autoImplicit false
variable {k N : ℕ} [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool) (I : Reduced N)

open BitYFeasible (Small)
open BitYBackend (Rate)
open Filter

structure Case where
  k : ℕ
  N : ℕ
  [nz : NeZero N]
  l : Load k N
  x : l.D.Probes
  u : List Bool
  I : Reduced N
  C : ℕ
attribute [instance] Case.nz

namespace Case
variable (s : Case)
def obj := ctx s.l s.x s.u
def joint := both s.l s.x s.u s.I
def strip := seed s.l s.I
def answer := Class.returned (some s.I)
def scale := s.k.size + s.N.size + width s.obj + width (Config.value s.l) + s.C +
  BitYGuarded.allCost s.N + ClassCall.price s.k s.N
def charge := debit s.l s.x s.u s.I s.C

theorem strip_bound : width s.strip ≤ 4*s.N.size + width s.answer + width (Config.value s.l) +
    width (counts zeroCounts) + 12 := by
  have h := Genus.width_num s.N
  simp only [strip,seed,packet,answer,Class.returned,cap,Config.value,TreeIO.pair_width,TreeIO.nil_width]
  have z : width (num 0)=1 := rfl
  omega

theorem small : Small scale charge := by
  let c := Small.const (w:=scale)
  have w := Small.scale (w:=scale)
  have x : Small scale (fun s=>width s.obj) := w.mono fun s=>by unfold scale;omega
  have r : Small scale (fun s=>width s.answer) :=
    ((c 20).mul (w.add (c 5))).mono fun s=>by
      apply (Class.width_returned _).trans
      unfold scale; omega
  have j : Small scale (fun s=>width s.joint) :=
    ((r.add x).add (c 1)).mono fun s=> (TreeIO.pair_width s.answer s.obj).le
  have p : Small scale (fun s=>width s.strip) :=
    ((((((c 4).mul w).add r).add w).add (c (width (counts zeroCounts)))).add (c 12)).mono fun s=>by
      apply s.strip_bound.trans
      unfold scale;omega
  have kn : Small scale (fun s=>width (.pair (num s.k) (num s.N))) :=
    (((c 4).mul w).add (c 3)).mono fun s=>by
      have a := Genus.width_num s.k
      have b := Genus.width_num s.N
      rw [TreeIO.pair_width]
      unfold scale;omega
  have a : Small scale (fun s=>s.I.a.size) := (w.add (c 3)).mono fun s=>by
    apply (Class.class_width _).1.trans
    unfold scale;omega
  have b : Small scale (fun s=>(gcdOut s.I).size) := w.mono fun s=>by
    apply (Nat.size_le_size (gcd_spec s.I).1).trans
    unfold scale;omega
  have q : Small scale (fun s=>BitYGuarded.allCost s.N) := w.mono fun s=>by unfold scale;omega
  have g : Small scale (fun s=>ClassCall.price s.k s.N) := w.mono fun s=>by unfold scale;omega
  have t : Small scale (fun s=>s.C) := w.mono fun s=>by unfold scale;omega
  have ask := TreeIO.small (b:=fun _=>true) header x kn (c 10)
  have put := TreeIO.small (b:=fun _=>true) sourcePair j j (c 4)
  have route := RawPair.small (k:=fun _=>0) exportCode j (c 0) a b (q.add (c 100))
  have setup := TreeIO.small (b:=fun _=>false) init j p (((c 2).mul t).add (c 100))
  have query := (((((c 3).mul x).add r).add (c 10)).add put)
  have aug := (((((c 5).mul r).add ((c 4).mul j)).add query).add (c 20))
  have first := (((c 3).mul x).add (c 6)).add (c 1)
  have fee := first.add ((((ask.add (c 1)).add g).add (c 1)).add ((aug.add (c 1)).add route))
  exact (((fee.add j).add (setup.add (c 2))).add (c 10))

end Case

def allowance (k N C : ℕ) :=
  (k.size + N.size + Supply.size k N + C + C + BitYGuarded.allCost N + ClassCall.price k N + 2)^Classical.choose Case.small

theorem rate {C : ℕ→ℕ} (late : 15≤k)
    (h : Rate (X:=fun _=>Unit) 0 (fun N _=>C N)) :
    Rate (X:=fun _=>Unit) 0 (fun N _=>allowance k N (C N)) :=
  ((((((((Rate.c k.size).add Rate.bits).add (Supply.size_rate late)).add h).add h).add
    BitYGuarded.cost_rate).add (ClassCall.price_rate late)).add (Rate.c 2)).pow _

theorem debit_le {C : ℕ} (geo : Probe.FieldsSmall k N) (short : u.length ≤ Opening.limit k N)
    (size : width (Config.value l)≤ C) : debit l x u I C ≤ allowance k N C := by
  let s : Case := ⟨k,N,l,x,u,I,C⟩
  have h := Supply.ctx_size l x geo short
  have f : debit l x u I C ≤ (s.scale + 2)^Classical.choose Case.small := Classical.choose_spec Case.small s
  refine f.trans (Nat.pow_le_pow_left ?_ _)
  simp only [Case.scale,Case.obj,ctx,s]
  omega

end BitTape.Private.Capture.Boot
#print axioms BitTape.Private.Capture.Boot.debit_le
