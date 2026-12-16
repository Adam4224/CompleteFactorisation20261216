module

public import BitTapeArenaWalk
public import BitTapeVerifyFinish
public import BitTapeSubcall

@[expose] public section

namespace BitTape.Arena
variable {r l : ℕ} {s : BitXHeap.State r l} {o : List Bool} {d : Option ℕ}
set_option maxHeartbeats 2300000

def verifyLink : Link Verify.Finish.Port (Stack r) where
  toSlot
    | .x => some (.input)
    | .raw => some (.emit)
    | .d => some (.data)
    | .status => some (.flag)
  fromSlot
    | .input => some (.x)
    | .emit => some (.raw)
    | .data => some (.d)
    | .flag => some (.status)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl


def checkBody : Block (Stack r) :=
  (once .status (fun _ => .pop)).seq (verifyLink.subcall Verify.Finish.block)

def check : Block (Stack r) := checkBody.loop .status

def payload (n : ℕ) : Option ℕ → L
  | none => []
  | some a => bits (BitXHeap.encode n a)

def checkedBank (s : BitXHeap.State r l) (d : Option ℕ) :=
  changeAt (changeAt (bank s []) .data (payload s.input.length d)) .flag [.bit d.isSome]

def keep : Stack r → Bool
  | .input | .flag | .data => true
  | _ => false

def output (r : ℕ) (x : List Bool) (d : Option ℕ) : Store (Stack r) Cell
  | .input => bits x
  | .data => payload x.length d
  | .flag => [.bit d.isSome]
  | _ => []

theorem check_exec (h : transcript s o) :
    check.Exec (stoppedBank s o true) (checkedBank s (s.out.finish s.input))
      (Verify.Finish.price s.input.length o.length+5) := by
  have a := once_exec (m:=stoppedBank s o true) (s:=bank s o) .status (fun _ => .pop)
    rfl (by intro j e; exact other _ e _)
  have b := verifyLink.subrun (Verify.Finish.exec s.input o) (m:=bank s o)
    (s:=checkedBank s (Verify.finishValue s.input o))
    (by intro i; cases i <;> rfl) (by
      intro i; cases i <;> try rfl
      case d =>
        change Verify.Finish.candidate s.input o=payload _ _
        unfold Verify.Finish.candidate
        cases Verify.finishValue s.input o <;> rfl)
    (by intro j e; cases j <;> first | rfl | cases e)
  rw [show Verify.finishValue s.input o=s.out.finish s.input by
    unfold Verify.finishValue; rw [show s.out=_ from h]] at b
  have c := Block.exit checkBody (m:=checkedBank s (s.out.finish s.input)) (i:=.status) rfl
  exact ((a.seq b).iter (by nofun) c).mono (by omega)

theorem check_any (h : transcript s o) (ans : Bool)
    (e : d=if ans then s.out.finish s.input else none) :
    ∃ m, check.Exec (stoppedBank s o ans) m (Verify.Finish.price s.input.length o.length+5) ∧
      Sweep.retain keep m=output r s.input d := by
  subst d
  cases ans
  · exact ⟨_,(Block.exit checkBody (m:=stoppedBank s o false) (i:=.status) rfl).mono
      (by omega),by funext i; cases i <;> rfl⟩
  · exact ⟨_,check_exec h,by funext i; cases i <;> rfl⟩

end BitTape.Arena
#print axioms BitTape.Arena.check_any
