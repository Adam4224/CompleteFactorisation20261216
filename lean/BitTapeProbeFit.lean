module

public import BitTapeProbeMount
public import BitTapeProbeDriver

@[expose] public section

/-! From a reached setup record to the exact probe boundary. -/
noncomputable section
namespace BitTape.Probe
open BitTape.Compact (Stack bin)
open BitTape.Opening (stage wire head limit)
open BitYCutoff (g f)
open BitZPrice (index)
open BitYBackend (Rate)
open LateAuxiliarySchedule (base)
open BitTape.PreHit
open Filter
set_option maxHeartbeats 4500000
set_option maxRecDepth 43000
set_option synthInstance.maxSize 200000
variable {k N K q : ℕ} {u w t v : List Bool}

open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open BitYSetup (sizeFast)
open Opening (record reader)
variable {X : ℕ → Type}

def bound (k K q N : ℕ) := ScanReader.limit (budget k K q N (limit k N))

theorem fits (late : 15≤k) (K q : ℕ) :
    Rate (X:=X) (2*base k) (fun N _ => time k K q N) := by
  have b := Opening.bill_rate (X:=X) late
  have lim : Rate (X:=X) 0 (fun N _ => limit k N) := ((Rate.c 10).left b).add (.c 1)
  have z : Rate (X:=X) 0 (fun N _ => size k N) :=
    ((Rate.c 4).left ((lim.add (.c k.size)).add .bits)).add (.c 5)
  have st : Rate (X:=X) 0 (fun N _ => setup k N (limit k N)) :=
    ((b.add (Opening.poly (BitYDispatch.small_setup k))).add ((Rate.c 24).left lim)).add (.c 150)
  have cap' := cap_rate (X:=X) late K q
  have sm := (((Rate.bits (X:=X)).add (.c 2)).pow (BitYSeed.exp sizeFast))
  have calls : Rate (X:=X) (base k/2) (fun N _ => budget k K q N (limit k N)) :=
    (((((Rate.c 4).left st).add sm).widen cap'.sign).add cap').add ((Rate.c 100).widen cap'.sign)
  have a := ScanReader.rate program (z.widen cap'.sign) calls
  rw [show 4*(base k/2)=2*base k by ring] at a
  have u := (((Opening.boot_rate (X:=X) k).add (.c 1)).add
    (((Rate.c 7).left lim).add (.c 3))).add (.c 1)
  exact (u.widen a.sign).add a

theorem received [NeZero N] (h : Valid k K q N) (r : Ready k N) {p : record k N}
    (e : Main.setup r u=some (.row p,[])) (l : Main.Loaded k N (mainIndex N) (auxiliaryIndex k N))
    (eq : l.p=p) (len : u.length ≤ limit k N)
    {x : l.D.Probes} (g : l.probes=some (some x,t)) :
    ∃ v, l.tape=v++t ∧ v.length ≤ bound k K q N ∧ (family l).read v=some (some x,[]) ∧
      block.Exec (Opening.stage N (index k N) (f k N) 0 u) (stage₃ k N u v) v (time k K q N) := by
  have f := h r p u ((Opening.reads r u).trans e) l eq
  obtain ⟨v,ev,sz,hit,run⟩ := ScanReader.consumed f ((same l).trans g)
  refine ⟨v,ev,sz.trans ?_,hit,exec len run⟩
  unfold bound ScanReader.limit budget setup
  omega

end BitTape.Probe
#print axioms BitTape.Probe.fits
#print axioms BitTape.Probe.received
