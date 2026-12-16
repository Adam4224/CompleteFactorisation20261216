module

public import BitTapeProbeDigits

@[expose] public section

/-! A query uses an encoded address and the exact header/transcript
buffer. The cost estimate is uniform in the accepted draws. -/
noncomputable section
namespace BitTape.Probe
open BitXCode (T num)
open BitYCost (Within Call)
open BitYSeed (fast_mainDegree fast_auxiliaryDegree unary_count binary_count)
open BitSeedSelection.IntegerSchedule (mainDegree_eq auxiliaryDegree_eq)
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open BitYBackend (Rate)
open BitYSetup (σ Assembled sizeFast)
open BitTape.Opening (head parser bill reader record)
open NativeLiteralPrimeTest (test correct)
open FairStoppedSuffix (Reader)
open LateAuxiliarySchedule (base)
open Filter
set_option maxHeartbeats 640000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 32000
variable {k N K q : ℕ} {u w t : List Bool}
open BitTape.PreHit
open BitXCode (RRun Rel)
open BitYFamily (Lookups slot)
open BitYFlag (PricedProbe)
open BitYProbeCount (access)
open NativeMixedLedger (FieldSlot)
open NativeProbeIdealField (count)

open Opening (limit)

def lookupFee (n : ℕ) := n*(15*n+30)
theorem access_le {n m : ℕ} (e : n ≤ m) : access n ≤ lookupFee m := by
  have small := (BitYSparse.self_size _).trans e
  unfold access lookupFee
  gcongr

def visits (k K q N t : ℕ) :=
  40*span N (size k N) t+40*(8*primeBits N+3)+
    (budget k K q N (limit k N)+24*t+lookupFee N.size+lookupFee (N.size^8)+160)+40

def queryCost (k K q N t : ℕ) := TreeIO.cubic accessor (visits k K q N t)

theorem query [NeZero N] (r : Ready k N) (l : Main.Loaded k N (mainIndex N) (auxiliaryIndex k N))
    (valid : Access k K q N) (geom : FieldsSmall k N) (e : (reader r).read u=some (.row l.p,[]))
    {x : l.D.Probes} (seen : (family l).read w=some (some x,[]))
    (i : FieldSlot N.size) (j : Fin (count (l.D.P i))) (t : ℕ)
    (small : u.length≤limit k N) (short : w.length≤t) :
    (TreeIO.body accessor).Exec (TreeIO.state (request (N:=N) (header k N u) w i j.val) true)
      (TreeIO.state (digits (x i j)) false) (queryCost k K q N t) := by
  have f := lookup r l valid e seen i j
  obtain ⟨h,g⟩ := geom l x i
  have z := span_le i (j.isLt.le.trans h) small short
  have y := g j
  have b : budget k K q N u.length ≤ budget k K q N (limit k N) := by
    unfold budget setup
    omega
  have a := access_le h
  have c := access_le (le_refl N.size)
  have k₀ : charge (budget k K q N u.length) w.length N.size (count (l.D.P i)) ≤
      budget k K q N (limit k N)+24*t+lookupFee N.size+lookupFee (N.size^8)+160 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add b (Nat.mul_le_mul_left 24 short)) c) a) _
  have pay : TreeIO.visits (request (N:=N) (header k N u) w i j.val) (digits (x i j))
      (charge (budget k K q N u.length) w.length N.size (count (l.D.P i))) ≤ visits k K q N t :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 40 z) (Nat.mul_le_mul_left 40 y)) k₀) _
  exact (TreeIO.one f).mono (TreeIO.cubic_bound accessor _ _ false _ _ pay)

variable {X : ℕ → Type}
theorem cost_rate (late : 15≤k) (K q : ℕ) {d : ℕ → ℕ}
    (len : Rate (X:=X) (base k/2) (fun N _ => d N)) :
    Rate (X:=X) (3*base k/2) (fun N _ => queryCost k K q N (d N)) := by
  have b := Opening.bill_rate (X:=X) late
  have lim : Rate (X:=X) 0 (fun N _ => limit k N) := ((Rate.c 10).left b).add (.c 1)
  have z : Rate (X:=X) 0 (fun N _ => size k N) :=
    ((Rate.c 4).left ((lim.add (.c k.size)).add .bits)).add (.c 5)
  have st : Rate (X:=X) 0 (fun N _ => setup k N (limit k N)) :=
    ((b.add (Opening.poly (BitYDispatch.small_setup k))).add ((Rate.c 24).left lim)).add (.c 150)
  have cap' := cap_rate (X:=X) late K q
  have u := Rate.bits (X:=X)
  have sm := (u.add (.c 2)).pow (BitYSeed.exp sizeFast)
  have calls : Rate (X:=X) (base k/2) (fun N _ => budget k K q N (limit k N)) :=
    (((((Rate.c 4).left st).add sm).widen cap'.sign).add cap').add ((Rate.c 100).widen cap'.sign)
  have rs : Rate (X:=X) (base k/2) (fun N _ => span N (size k N) (d N)) :=
    ((((((Rate.c 4).left u).add ((Rate.c 4).left (u.pow 8))).widen len.sign).add
      ((Rate.c 4).left len)).add (z.widen len.sign)).add ((Rate.c 10).widen len.sign)
  have lp {a : BitYBackend.Cost X} (p : Rate 0 a) : Rate (base k/2) (fun N x => lookupFee (a N x)) :=
    (p.left (((Rate.c 15).left p).add (.c 30))).widen len.sign
  have v : Rate (X:=X) 0 (fun N _ => primeBits N) := ((u.pow 7).pow 8).add (.c 1)
  have charge := ((((calls.add ((Rate.c 24).left len)).add (lp u)).add (lp (u.pow 8))).add
    ((Rate.c 160).widen len.sign))
  have h : Rate (X:=X) (base k/2) (fun N _ => visits k K q N (d N)) :=
    ((((Rate.c 40).left rs).add
      (((Rate.c 40).left (((Rate.c 8).left v).add (.c 3))).widen len.sign)).add charge).add
        ((Rate.c 40).widen len.sign)
  exact (TreeIO.cubic_rate accessor h).widen (by linarith)

end BitTape.Probe
#print axioms BitTape.Probe.query
#print axioms BitTape.Probe.cost_rate
