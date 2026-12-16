module

public import BitTapePackData
public import BitTapePreHitMainJoined

@[expose] public section

/-! Exact packing boundary. Input registers are reclaimed and every
nonempty output is a public register of the existing joined solver. -/
noncomputable section
namespace BitTape.Packing
open BitXCode (T num)
open BitTape.TreeIO (width tape)
open BitTape.Compact (bin)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 60000
variable {k N : ℕ}

open BitYBackend (Final)

abbrev Wide := Input ⊕ PreHit.Main.Joined.Stack

def initial (z : Final k N) (ctx : T) : Store Wide Cell :=
  Sum.elim (input z ctx) (fun _ => [])

def output (z : Final k N) : Store Wide Cell :=
  Sum.elim (fun _ => []) (PreHit.Main.Joined.initial z)

end BitTape.Packing
#print axioms BitTape.Packing.initial
