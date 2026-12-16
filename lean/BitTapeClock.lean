module

public import BitTapePairCost
public import BitZPrice

@[expose] public section

/-! A uniform deterministic block to prepare both binary parameters
from N and the schedule index. The polynomial degree is independent
of N and of every branch taken during the subsequent attempt. -/
noncomputable section
namespace BitTape.Clock
open BitXCode (T)
open BitYParameters (Query width)
open BitYFeasible (Small)
open BitZPrice (index)
open BitYCutoff (f)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

def fee (p : T) (d N k : ℕ) :=
  Pair.cost N k (BitZClock.budget p d N k) (index k N) (f k N)

theorem exec {p : T} {d : ℕ} (h : Computes p d) (N k : ℕ) (pos : 0<N) :
    (Pair.block p).Exec (Pair.input N k) (Pair.output N (index k N) (f k N)) (fee p d N k) := by
  obtain ⟨t,v,rep,top,o,len,run⟩ := h N k pos
  exact Pair.finish (p:=p) (N:=N) (k:=k) (n:=BitZClock.budget p d N k)
    (t:=t) (a:=index k N) (b:=f k N) v rep top len run

theorem small (p : T) (d : ℕ) : Small width (fun s => fee p d s.N s.k) :=
  Pair.price_small (N:=Query.N) (k:=Query.k) (a:=fun s => index s.k s.N) (b:=fun s => f s.k s.N)
    BitZClock.digits BitZClock.input_bits (BitZClock.clock_bound p d)
    BitYParameters.packed_index.width BitYParameters.timeout.width

structure Generator where
  block : Block Pair.Port
  degree : ℕ
  run : ∀ N k : ℕ, 0<N → block.Exec (Pair.input N k) (Pair.output N (index k N) (f k N))
    ((N.size+k+2)^degree)

theorem exists_generator : Nonempty Generator := by
  obtain ⟨p,d,h⟩ := uniform
  obtain ⟨e,b⟩ := small p d
  exact ⟨Pair.block p,e,fun N k pos => (exec h N k pos).mono (b ⟨N,k,pos⟩)⟩

def engine : Generator := Classical.choice exists_generator

theorem paid (N k : ℕ) (pos : 0<N) : engine.block.Paid
    (Pair.input N k) (Pair.output N (index k N) (f k N)) (2*(N.size+k+2)^engine.degree) :=
  (engine.run N k pos).paid

end BitTape.Clock
#print axioms BitTape.Clock.paid
