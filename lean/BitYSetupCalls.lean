module

public import BitYSetupCharged

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)


def PricedRow (n K : ℕ) : Rel (Accepted n) := fun a x =>
  ∀ j, Call x.right.right.right.left (num j.val) (integer (a.field j)) K

abbrev PricedRows (n m K : ℕ) := RP (PricedRow n K) (RL (PricedRow m K))

variable {N n m K A B : ℕ} {r t ρ : T} {bits : List Bool} {p : Records n m}

theorem from_rows {size : p.2.length=N.size} (h : PricedRows n m K p r) :
    Forms p size r K := by
  obtain ⟨u,w,rfl,hm,ha⟩ := h
  intro i
  cases i with
  | none =>
    refine ⟨_,?_,hm⟩
    intro z
    exact ((Within.no Within.arg Within.outer.right.right.right.left).snd.snd.snd.fst).mono
      (by omega)
  | some i =>
    have ht : i.val < p.2.length := size.symm ▸ i.isLt
    obtain ⟨x,e,hx⟩ := nth ha i.val ht
    refine ⟨_,?_,hx⟩
    intro z
    have mon : access i.val ≤ access N.size := by
      unfold access
      exact Nat.mul_le_mul i.isLt.le (by have := Nat.size_le_size i.isLt.le; omega)
    exact ((Within.yes Within.arg (Within.app .lam
      (Within.arg.left.mk Within.outer.right.right.right.right) (e _))).snd.snd.snd.fst).mono (by omega)

def NextCalls (t u s w y : T) (B : ℕ) :=
  ∃ a b c d e f i j k l m n o,
    Call t u a i ∧ Call a (.pair metadata s) b j ∧ Call b .nil c k ∧
    Call c (.pair form s) d l ∧ Call d .nil e m ∧ Call e .nil f n ∧
    Call f w y o ∧ i+j+k+l+m+n+o ≤ B

theorem next_counted (h : Layout N n m r A bits t ρ) {u w y : T}
    (call : NextCalls t u (σ N n m r) w y B) (fee : ℕ) :
    Within callback (chargedEnv (accepted u w fee) callback ρ) y (B+300) := by
  obtain ⟨a,b,c,d,e,f,i,j,k,l,m',n',o,ha,hb,hc,hd,he,hf,hg,lim⟩ := call
  let z := accepted u w fee
  let v := chargedEnv z callback ρ
  have s := pack h z
  have ht := exact_cost (BitYTrie.frame_counted 1 t (ρ:=v) h.rest)
  have x := ha.run ht (Within.arg.left.left.left.left)
  have y' := hc.run (hb.run x (Within.literal.mk s)) .literal
  have z' := hf.run (he.run (hd.run y' (Within.literal.mk s)) .literal) .literal
  exact (hg.run z' Within.arg.left.left.right).mono (by omega)

variable {k : ℕ} [NeZero N] {D : Data k N n m}
  {next : Runtime D (Option (Factor N) × List Bool)}
  {size : p.2.length=N.size} {same : ∀ i, recordForm p size i=(D.P i).form}
  {aux : ∃ fs,D.auxResult=.row fs}

def probed {k N n m : ℕ} [NeZero N] {D : Data k N n m} {p : Records n m}
    (size : p.2.length=N.size) (same : ∀ i, recordForm p size i=(D.P i).form)
    (ok : Correct) (A : ℕ) (bits : List Bool) :=
  let F := recordForm p size
  let a := cache N F (width N)
  let cert := BitPrivateInitializedSlot.cache_eq D.P F same (width N)
  BitProbePaidCursor.family D.P F same a cert ok A bits

def Continue {k N n m : ℕ} [NeZero N] {D : Data k N n m} {p : Records n m}
    (size : p.2.length=N.size) (same : ∀ i, recordForm p size i=(D.P i).form)
    (aux : ∃ fs,D.auxResult=.row fs) (next : Runtime D (Option (Factor N) × List Bool))
    (ok : Correct) (A : ℕ) (bits : List Bool) (r t : T) (B : ℕ) :=
  ∀ x xs u w, (probed size same ok A bits).1=some (some x,xs) →
    Lookups (Q D.P) (access N.size+15) x u → RL RB xs w →
    ∃ y, NextCalls t u (σ N n m r) w y B ∧ RAnswer N (runNext size same aux next x xs) y

theorem compose (h : Layout N n m r A bits t ρ) {ok : Correct}
    (nextCost : Continue size same aux next ok A bits r t B)
    {z : ℕ} {v : T}
    (run : Within (driver reportProgram) (ctx N n m r ρ A bits) v z)
    (rel : RRun (Lookups (Q D.P) (access N.size+15)) (probed size same ok A bits) v) :
    ∃ y, Within body ρ y (z+(N.size+2)^BitYSeed.exp sizeFast+1000+B) ∧
      RCharge N (post (probed size same ok A bits) (runNext size same aux next)) y := by
  have more : ∀ x xs u w, (probed size same ok A bits).1=some (some x,xs) →
      v=accepted u w (probed size same ok A bits).2 →
      Lookups (Q D.P) (access N.size+15) x u → RL RB xs w →
      ∃ y, Within callback (chargedEnv v callback ρ) y (B+300) ∧
        RAnswer N (runNext size same aux next x xs) y := by
    rintro x xs u w e rfl hx hw
    obtain ⟨y,call,out⟩ := nextCost x xs u w e hx hw
    exact ⟨_,next_counted h call _,out⟩
  obtain ⟨y,e,hy⟩ := finish_counted rel more
  exact ⟨y,(Within.app .lam (prepare h run) e).mono (by omega),hy⟩

end
end BitYSetup
#print axioms BitYSetup.compose
