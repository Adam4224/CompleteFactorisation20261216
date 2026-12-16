module

public import BitTapePrivateBootEnd
public import BitYPrivateCaptureStart

@[expose] public section

/-! Join the physical guard branch to the slot induction. Retain the
actual unread suffix and allow every accepted initial class its own
reservation proof. -/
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 120000
set_option autoImplicit false
variable {k N : ℕ} [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool) (I : Reduced N)

open MainPrivateScreenScan (Counts)
open BitYPrivate (captureSlotValue captureWalk capture_source captureStart share CaptureQuota)

def sampler := DrawCode.cursor l.rh l.grh k N
def screen : BitPrivateDirectDriver.Screen N := fun _=>BitPrivatePaidScreen.mount l.D l.table l.rh l.grh l.pos

def Tariff (R : Draw.Block Port) (gain K : ℕ) : Prop :=
  ∀ I : Reduced N, ∃ (cost : ℕ → Counts→List Bool→ℕ) (valid : Counts→Prop) (reserve : Counts→ℕ) (ordinary : ℕ),
    let code := PairCode.ofAccepted I
    let next := captureSlotValue (sampler l) (screen l) code
    valid zeroCounts ∧ CaptureQuota next cost valid reserve ∧
    Laps N R (ctx l x u) code (cap l) next cost valid (BitXUncut.margin N) ordinary (raw k N) gain ∧
    (raw k N+1)*(ordinary+2)+reserve zeroCounts+1 ≤ K

def Replay (R : Draw.Block Port) (gain B : ℕ) (w : List Bool) :=
  ∀ (a : ℕ) (out : ReachedPublicCursor.Private N) (t : List Bool),
    (l.stage x w).capture=(some (a,out),t) →
    ∃ (v : List Bool) (m : Store Port Cell) (I : Reduced N), w=v++t ∧ a=I.a ∧
      retainedTerminal (ctx l x u) (.ofAccepted I) .blank out m ∧
      FactorSpace .blank out m (raw k N) gain ∧ (body R).Exec (entry (ctx l x u)) m v B

variable {l x u}
theorem run {R : Draw.Block Port} {C A gain K : ℕ} {w : List Bool} (odd : Odd N)
    (ok : Call Config.code (ctx l x u) (Config.value l) C)
    (le : ∀ I, debit l x u I C ≤ A)
    (paid : Tariff l x u R gain K)
    (space : ∀ a out t, (l.stage x w).capture=(some (a,out),t) → BitXUncut.margin N≤ t.length) :
    Replay l x u R gain (A+K) w := by
  intro a out t hit
  have pad := space a out t hit
  change BitPrivateCapture.run (sampler l) (screen l) (cap l) (raw k N) w=(some (a,out),t) at hit
  rw [capture_source] at hit
  unfold captureStart at hit
  rcases h : sampler l w with ⟨_|I,s⟩
  · rw [h] at hit; cases hit
  rw [h] at hit
  dsimp only at hit
  have cost := le I
  unfold debit at cost
  cases check : PrivateChronological.guard N (PairCode.ofAccepted I).a with
  | some d =>
    rw [check] at hit
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ : (I.a=a ∧ (.factor d [] : ReachedPublicCursor.Private N)=out) ∧ s=t := by
      simp only [Prod.mk.injEq,Option.some.injEq] at hit
      exact hit
    obtain ⟨v,wv,f⟩ := draw_ok l x u I l.rh l.grh odd pad h
    obtain ⟨yes,last⟩ := stopped l x u I check
    have g := f.seq (Draw.Block.choose_yes (D:=ready.seq (loop R)) (cond:=found) yes last.draw)
    rw [List.append_nil] at g
    exact ⟨v,_,I,wv,rfl,⟨.blank,rfl⟩,space_end (ctx:=ctx l x u) (I:=.ofAccepted I) .blank (.factor d [] : ReachedPublicCursor.Private N) _ _,g.mono (by omega)⟩
  | none =>
    rw [check] at hit
    let next := captureSlotValue (sampler l) (screen l) (PairCode.ofAccepted I)
    change share I.a (captureWalk (cap l).rows next (raw k N) 0 zeroCounts s)=(some (a,out),t) at hit
    rcases e : captureWalk (cap l).rows next (raw k N) 0 zeroCounts s with ⟨_|z,left⟩
    · rw [e] at hit; cases hit
    rw [e] at hit
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ : (I.a=a ∧ z=out) ∧ left=t := by
      simpa only [share,Option.map_some,Prod.mk.injEq,Option.some.injEq] using hit
    obtain ⟨meter,valid,reserve,n,start,quota,laps,credit⟩ := paid I
    obtain ⟨b,m,sb,stop,fit,move⟩ := Capture.exec laps quota start (L:=.blank) (h:=raw k N) (b:=0) (by simp) (Nat.zero_le _) pad e
    have room : BitXUncut.margin N ≤ s.length := by rw [sb,List.length_append];omega
    obtain ⟨v,wv,f⟩ := draw_ok l x u I l.rh l.grh odd room h
    obtain ⟨no,go⟩ := started l x u I ok check
    have g := f.seq (Draw.Block.choose_no (P:=Boot.stop.draw) (cond:=found) no (go.seq move))
    rw [List.nil_append] at g
    exact ⟨v++b,m,I,by rw [wv,sb,List.append_assoc],rfl,stop,fit,g.mono (by omega)⟩

end BitTape.Private.Capture.Boot
#print axioms BitTape.Private.Capture.Boot.run
