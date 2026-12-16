module

public import BitTapePreHitMainBundleEnd

@[expose] public section

/-! Mount the field stream on the clock port. The actual deadline
tally is owned by the outer quota wrapper on its separate tape. -/
noncomputable section
namespace BitTape.PreHit.Main.Bundle
open BitTape.Compact (bin)
open BitXHeap (Safe encode)
open BitYBackend (Rate Cost Final)
open BitYCutoff (f)
open BitZPrice (index)
open LateAuxiliarySchedule (base)
open BitPublicAttempt (Ready)
open FifthIncomingNormalization (M)
open ReachedVerifiedFactorOutput (Factor)
open Filter
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 200000
variable {k N n : ℕ} {w tail : List Bool}
open Front (Mem Wide bank source Direct)
open BitTape.PreHit.Main.Joined (answer pair rational scalar route returned)

open Front (padded direct? padLink pad outer)

def attach : Link Slot Wide where
  toSlot
    | .inl (.inr .factor) => some (.inl .d)
    | .inl i => some (.inr i)
    | .inr _ => some (.inl .clock)
  fromSlot
    | .inl .d => some (.inl (.inr .factor))
    | .inl .clock => some (.inr ())
    | .inl _ => none
    | .inr (.inr .factor) => none
    | .inr i => some (.inl i)
  forward := by
    rintro ((a|a)|_) i h
    · cases h;rfl
    · cases a <;> cases h <;> rfl
    · cases h;rfl
  backward := by
    rintro (a|a|a) i h
    · cases a <;> cases h <;> rfl
    · cases h;rfl
    · cases a <;> cases h <;> rfl

def release (c : Store Compact.Stack Cell) (v : Joined.Mem) (extra : List Cell) : Mem
  | .inl .clock => extra
  | i => Front.release c v i

def dispatch (P : Block Slot) := Draw.Block.choose direct? pad (attach.drawSub (solver P))
variable (B : Draw.Block Wide) (P : Block Slot)
def full := B.seq (dispatch P)

def producer := outer.drawSub (full B P)

theorem credit {s : Mem} {u : List Bool} {d : ℕ}
    (h : (full B P).Exec (source k N) s u n)
    (time : n≤f k N) (consumed : u <+: w)
    (safe : Safe N d) (ret : s (.inl .d)=bits (encode N.size d)) :
    Quota.Credit (producer B P) N k w := by
  let link := outer.extend (full B P).Aux
  let input := Compact.source N (index k N) (f k N)
  let r := Block.fill (Wide ⊕ (full B P).Aux) input
  have e : link.ports.put r (Block.fill (full B P).Aux (source k N)) = r := by
    apply link.place
    · rintro ((i|i)|a) <;> rfl
    · intro i h; rfl
  have g := Draw.Runs.wire (h.mono time) link.ports r
  rw [e] at g
  refine ⟨link.ports.put r (Block.fill (full B P).Aux s),u,d,g,consumed,safe,?_⟩
  exact ret

theorem direct {s : Mem} {d : ℕ}
    (safe : Safe N d) (input : s (.inl .x)=bin N) (out : s (.inl .d)=bin d) :
    (dispatch P).Exec s (padded s N d) [] (5*N.size+10+2) := by
  have test : direct? (peek s)=true := by
    unfold direct? peek
    rw [out]
    unfold Compact.bin
    cases e : d.size with
    | zero => have := Nat.size_pos.mpr (Nat.zero_lt_of_lt safe.1);omega
    | succ k => rfl
  apply Draw.Block.choose_yes test
  apply Block.Exec.draw
  apply padLink.subrun (PrePad.exec safe.2.1)
  · intro i;cases i
    · exact input.symm
    · exact out.symm
  · intro i;cases i <;> rfl
  · rintro (i|i) h
    · cases i <;> first | rfl | cases h
    · rfl

theorem invoke {z : Final k N} {c : Store Compact.Stack Cell} {s : Joined.Mem}
    {params rest : List Cell} (off : c .d=[]) (raw : c .clock=params)
    (h : (solver P).Exec (frame (Joined.initial z) params) (frame s rest) w n) :
    (dispatch P).Exec (bank c (Joined.initial z)) (release c s rest) w (n+2) := by
  have test : direct? (peek (bank c (Joined.initial z)))=false := by
    change (c .d).head?.isSome=false
    rw [off];rfl
  apply Draw.Block.choose_no test
  apply attach.drawRun h
  · rintro ((i|i)|i)
    · rfl
    · cases i <;> first | rfl | exact off.symm
    · exact raw.symm
  · rintro ((i|i)|i)
    · rfl
    · cases i <;> rfl
    · rfl
  · rintro (i|i|i) e
    · cases i <;> first | rfl | cases e
    · contradiction
    · cases i <;> first | rfl | cases e

end BitTape.PreHit.Main.Bundle
#print axioms BitTape.PreHit.Main.Bundle.credit
#print axioms BitTape.PreHit.Main.Bundle.invoke
