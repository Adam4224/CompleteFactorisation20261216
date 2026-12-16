module

public import BitTapePanelTrial
public import BitTapeVerify

@[expose] public section

/-! Fallback for small composites and for any index without a proved
success floor. A uniform N.size-bit guess costs only polynomial time. -/
namespace BitTape.Panel
open BitTape.Compact (Stack bin setup)
open BitXHeap (value encode verify)
open BitZFair (readPrefix)
set_option maxHeartbeats 1800000

def checkLink : Link Verify.Port Stack where
  toSlot
    | .x => some (.x)
    | .d => some (.d)
    | .status => some (.flag)
  fromSlot
    | .x => some (.x)
    | .d => some (.d)
    | .flag => some (.status)
    | _ => none
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by intro t i h; cases t <;> cases h <;> rfl


def yes (v : View Stack Cell) := decide (v .flag=some (.bit true))
def guessBlock := ((Block.copy (.x : Stack) .d (by nofun)).draw.seq
    ((unitLink .d).drawSub (SampleWord.block true false))).seq
    ((checkLink.subcall Verify.block).draw.seq
      (Draw.Block.choose yes (Block.clear .clock).draw (Block.clear .d).draw))

def guessed (N : ℕ) (x : List Bool) : Option ℕ :=
  if verify (encode N.size N) x then some (value x) else none

def guessCost (n : ℕ) := 3*n+4+1+(2*n+3)+1+(Verify.price n+1+(n+2+2))
def guess (N : ℕ) (w : Stream) : Shot :=
  let x := readPrefix N.size w
  ⟨x,guessed N x,guessCost N.size⟩

def mid (N : ℕ) (x : List Bool) (flag : List Cell) :=
  setup (bin N) [] [] [] (bits x) flag

theorem guessed_iff (N : ℕ) (x : List Bool) (size : x.length=N.size) :
    verify (encode N.size N) x=true ↔ BitXHeap.Safe N (value x) := by
  rw [BitXHeap.verify_iff _ _ (by simp [size]),BitXHeap.value_encode (Nat.lt_size_self _)]
  rfl

theorem check_guess (N : ℕ) (x : List Bool) (size : x.length=N.size) :
    (Draw.Block.choose yes (Block.clear .clock).draw (Block.clear .d).draw).Exec
      (mid N x [.bit (verify (encode N.size N) x)]) (Compact.output N (guessed N x)) [] (N.size+2+2) := by
  cases h : verify (encode N.size N) x
  · have a := Block.clear_exec (m:=mid N x [.bit false]) (s:=Compact.output N none)
      (a:=bits x) .d rfl rfl (by intro i e; cases i <;> first | rfl | cases (e rfl))
    rw [show (bits x).length=N.size by simp [bits,size]] at a
    simp only [guessed,h,Bool.false_eq_true,ite_false]
    exact Draw.Block.choose_no rfl a.draw
  · have e : Compact.output N (some (value x))=mid N x [.bit true] := by
      unfold Compact.output mid
      rw [Arena.payload,←size,BitXHeap.encode_value]
      rfl
    simp only [guessed,h,ite_true,e]
    have a := Block.clear_exec (m:=mid N x [.bit true]) (s:=mid N x [.bit true])
      (a:=[]) .clock rfl rfl (by intros; rfl)
    exact Draw.Block.choose_yes rfl (a.draw.mono (by simp))

theorem guess_run (N : ℕ) (x : List Bool) (size : x.length=N.size) :
    guessBlock.Exec (load N 0) (Compact.output N (guessed N x)) x (guessCost N.size) := by
  let t := encode N.size N
  have eq : t.length=x.length := by simp [t,size]
  have a := Block.copy_exec (m:=load N 0) (s:=mid N t []) (a:=bin N) .x .d (by nofun)
    rfl rfl rfl (by intro i e; cases i <;> first | rfl | cases (e rfl))
  rw [Compact.bin_len] at a
  have b := (unitLink .d).drawRun (SampleWord.random t x eq) (m:=mid N t []) (s:=mid N x [])
    (by intro i; rfl) (by intro i; rfl) (by intro i h; cases i <;> first | rfl | cases h)
  have c := checkLink.subrun (Verify.exec t x eq) (m:=mid N x [])
    (s:=mid N x [.bit (verify t x)]) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have d := (a.draw.seq b).seq (c.draw.seq (check_guess N x size))
  rw [List.nil_append,List.nil_append,List.append_nil,eq,size] at d
  exact d

theorem guess_exec (N : ℕ) (w : Stream) : Runs guessBlock N (load N 0) w (guess N w) := by
  have len : (readPrefix N.size w).length=N.size := by simp [readPrefix]
  refine ⟨guess_run N _ len,covers w _,?_⟩
  intro d h
  simp only [guess,guessed] at h
  split at h
  next e => cases h; exact (guessed_iff N _ len).mp e
  next => contradiction

end BitTape.Panel
#print axioms BitTape.Panel.guess_exec
