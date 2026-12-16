module

public import BitTapeOpeningMount
public import BitTapeOpenBoot
public import BitYClock

@[expose] public section

/-! Two deterministic seed closures, the complete numerical parser,
and an exact chronological transcript on one reserved public tape. -/
noncomputable section
namespace BitTape.Opening
open BitXCode (T num)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open BitYPre (reportedTree)
open BitPublicAttempt (Ready)
open MainInternalChildLoop (Outcome)
open TreeIO (width tape)
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 23000
variable {k N : ℕ} {w t u : List Bool}

open BitYCutoff (f g)
open BitZPrice (index)
open BitYBackend (Rate)
open Filter
open PreHit

def start := OpenBoot.block.draw.seq block
def price (k N : ℕ) := OpenBoot.price N k (g k N)+1+cost k N

variable [NeZero N] (r : Ready k N) {o : Outcome N (record k N)}

theorem setup_run (h : Main.setup r w=some (o,t)) :
    ∃ u,w=u++t ∧ u.length≤limit k N ∧ Main.setup r u=some (o,[]) ∧
      start.Exec (Compact.source N (index k N) (f k N))
        (stage N (index k N) (f k N) (SmallDivisor.out (divisor o)) u) u (price k N) := by
  obtain ⟨u,e,l,p,s⟩ := consumed r h
  exact ⟨u,e,l,p,(OpenBoot.exec N k (g k N) (f k N)).draw.seq (s _ _)⟩

theorem boot_rate {X : ℕ → Type} (k : ℕ) :
    Rate (X:=X) 0 (fun N _ => OpenBoot.price N k (g k N)) := by
  obtain ⟨p,m,h⟩ := BitYParameters.schedule
  obtain ⟨d,a⟩ := OpenBoot.uniform
  have n := Rate.bits (X:=X)
  have b : Rate (X:=X) 0 (fun N _ => (g k N).size) := by
    apply (((n.add (.c k)).add (.c 2)).pow m).mono
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N pos
    intro _
    have l := (h N k pos).2
    rw [BitYBatch.size_pack] at l
    omega
  exact ((((n.add (.c k.size)).add b).add (.c 2)).pow d).mono (Eventually.of_forall fun N _ => a _ _ _)

theorem price_rate {X : ℕ → Type} (late : 15≤k) : Rate (X:=X) 0 (fun N _ => price k N) :=
  ((boot_rate k).add (.c 1)).add (rate late)

end BitTape.Opening
#print axioms BitTape.Opening.setup_run
#print axioms BitTape.Opening.price_rate
