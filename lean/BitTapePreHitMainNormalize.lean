module

public import BitTapePreHitMainLoader
public import BitTapeOrderAnswerControl
public import BitTapeOrderControl
public import BitTapePrePad
public import BitTapeModUpdate
public import BitTapeSubcall

@[expose] public section

/-! The signed answer format is converted back to the fixed modulus
width. The scratch copy of the modulus supplies exactly that width. -/
namespace BitTape.PreHit.Main.Loader
open BitTape.Order
open BitTape.Order.Height (nat)
open BitTape.Pick.Scalar (num)
open MainInternalChildLoop (Outcome)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 60000
variable {N : ℕ}

def ready (s r : L) (N : ℕ) (v : L) : Store Reg Cell :=
  bank s [] r (nat N) [] [] [] v

def plain (s r n v : L) : Store Reg Cell := bank s [] r n [] [] [] v

def pad : Link Bool Reg where
  toSlot
    | false => some .modulus
    | true => some .points
  fromSlot
    | .modulus => some false
    | .points => some true
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro i j h;cases i <;> cases h <;> rfl

def strip : Block Reg := Control.one (fun _ => fun
  | .modulus | .points => .pop
  | _ => .stay)

def normalize := strip.seq (pad.subcall PrePad.block)

theorem signed (v : ℕ) : nat v=.bit false::Compact.bin v := by
  simp [nat,Add.term,Rect.Signed.tape,Rect.Signed.sign,Rect.nat,Compact.bin]

theorem normalize_run {v : ℕ} (hv : v<N) (s r : L) :
    normalize.Exec (ready s r N (nat v)) (plain s r [] (num N.size v)) (5*N.size+12) := by
  let p := plain s r (Compact.bin N) (Compact.bin v)
  have a : strip.Exec (ready s r N (nat v)) p 1 := by
    apply Control.exec
    intro i
    cases i <;> simp [ready,bank,plain,p,signed,Cmd.act]
  have b : (pad.subcall PrePad.block).Exec p (plain s r [] (num N.size v)) (5*N.size+10) := by
    apply pad.subrun (PrePad.exec hv)
    · intro i; cases i <;> rfl
    · intro i; cases i
      · rfl
      · simp [pad,Link.get,plain,bank,num,Mod.Update.low_eq,PrePad.bank]
    · intro i h; cases i <;> first | rfl | cases h
  exact (a.seq b).mono (by omega)

def unmark := Control.one (fun _ => fun
  | Reg.points => .pop
  | _ => .stay)

def extractFactor := unmark.seq (normalize.seq (Block.clear .src))

theorem extractFactor_run {v : ℕ} (hv : v<N) (s r : L) :
    extractFactor.Exec (ready s r N (.mark::nat v)) (plain [] r [] (num N.size v))
      (s.length+5*N.size+17) := by
  have a : unmark.Exec (ready s r N (.mark::nat v)) (ready s r N (nat v)) 1 := by
    apply Control.exec
    intro i; cases i <;> rfl
  have b : (Block.clear Reg.src).Exec (plain s r [] (num N.size v)) (plain [] r [] (num N.size v))
      (s.length+2) := Block.clear_exec _ rfl rfl (by
    intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  exact (a.seq ((normalize_run hv s r).seq b)).mono (by omega)

end BitTape.PreHit.Main.Loader
#print axioms BitTape.PreHit.Main.Loader.extractFactor_run
