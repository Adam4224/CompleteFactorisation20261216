module

public import BitTapePreHitMainFront

@[expose] public section

/-! One branch on the candidate port, reusing the caller's divisor
tape as the backend factor port. The timeout wrapper, not the successful
trace itself, is responsible for sweeping residual public tapes. -/
noncomputable section
namespace BitTape.PreHit.Main.Front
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

def padLink : Link Bool Wide where
  toSlot
    | false => some (.inl .x)
    | true => some (.inl .d)
  fromSlot
    | .inl .x => some false
    | .inl .d => some true
    | _ => none
  forward := by intro i port h;cases i <;> cases h <;> rfl
  backward := by rintro (port|port) i h;cases port <;> cases h <;> rfl;contradiction

def attach : Link Joined.Stack Wide where
  toSlot
    | .inr .factor => some (.inl .d)
    | port => some (.inr port)
  fromSlot
    | .inl .d => some (.inr .factor)
    | .inl _ => none
    | .inr (.inr .factor) => none
    | .inr port => some port
  forward := by
    rintro (a|a) port h
    · cases h; rfl
    · cases a <;> cases h <;> rfl
  backward := by
    rintro (a|a|a) port h
    · cases a <;> cases h; rfl
    · cases h; rfl
    · cases a <;> cases h <;> rfl

def release (c : Store Compact.Stack Cell) (v : Joined.Mem) : Mem
  | .inl .d => v (.inr .factor)
  | .inl i => c i
  | .inr (.inr .factor) => []
  | .inr port => v port

def padded (v : Mem) (N d : ℕ) : Mem
  | .inl .x => []
  | .inl .d => bits (encode N.size d)
  | i => v i

def direct? (v : View Wide Cell) := (v (.inl .d)).isSome
def pad := (padLink.subcall PrePad.block).draw
def dispatch (P : Block Joined.Stack) :=
  Draw.Block.choose direct? pad (attach.drawSub (Joined.solver P))
variable (B : Draw.Block Wide) (P : Block Joined.Stack)
def full := B.seq (dispatch P)

def outer : Link Wide Compact.Stack where
  toSlot
    | .inl i => some i
    | .inr _ => none
  fromSlot i := some (.inl i)
  forward := by rintro (i|i) port h <;> cases h;rfl
  backward := by intro port i h;cases h;rfl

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
    (off : c .d=[]) (h : (Joined.solver P).Exec (Joined.initial z) s w n) :
    (dispatch P).Exec (bank c (Joined.initial z)) (release c s) w (n+2) := by
  have test : direct? (peek (bank c (Joined.initial z)))=false := by
    change (c .d).head?.isSome=false
    rw [off];rfl
  apply Draw.Block.choose_no test
  apply attach.drawRun h
  · rintro (i|i)
    · rfl
    · cases i <;> first | rfl | exact off.symm
  · rintro (i|i)
    · rfl
    · cases i <;> rfl
  · rintro (i|i|i) e
    · cases i <;> first | rfl | cases e
    · contradiction
    · cases i <;> first | rfl | cases e

end BitTape.PreHit.Main.Front
#print axioms BitTape.PreHit.Main.Front.credit
#print axioms BitTape.PreHit.Main.Front.invoke
