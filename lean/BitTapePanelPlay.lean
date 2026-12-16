module

public import BitTapePanelGuess
public import BitTapeInspect

@[expose] public section

noncomputable section
namespace BitTape.Panel
open BitTape.Compact (Stack bin setup)
open BitXHeap (encode value )
open BitZFair (readPrefix)
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

def digits (N : ℕ) := N.size.size
def token (N : ℕ) (w : Stream) := readPrefix (digits N) w
def indexOf (N : ℕ) (w : Stream) := value (token N w)

def pick (P : Engine) :=
  Draw.Block.choose ready (trial P) guessBlock
def chosen (P : Engine) (N k : ℕ) (w : Stream) :=
  if k=0 then guess N w else attempt P N k w

theorem pick_exec (P : Engine) (N k : ℕ) (pos : 0<N) (w : Stream) :
    let s := chosen P N k w
    Runs (pick P) N (load N k) w {s with cost:=s.cost+2} := by
  by_cases e : k=0
  · subst k
    have a := guess_exec N w
    exact ⟨Draw.Block.choose_no rfl a.exec,a.reads,a.safe⟩
  · simp only [chosen,ite_eq_right e]
    have a := trial_exec P N k pos w
    have test : ready (peek (load N k))=true := by
      change (bin k).head?.isSome=true
      have v : 0<(bin k).length := by rw [Compact.bin_len];exact Nat.lt_size.mpr (by rw [pow_zero]; omega)
      cases h : bin k
      · rw [h] at v; contradiction
      · rfl
    exact ⟨Draw.Block.choose_yes test a.exec,a.reads,a.safe⟩

def options (P : Engine) :=
  ((unitLink .clock).drawSub (SampleWord.block true true)).seq (pick P)

def play (P : Engine) (N : ℕ) (w : Stream) :=
  let s := chosen P N (indexOf N w) (Fair.drop (digits N) w)
  add (token N w) (2*digits N+3) {s with cost:=s.cost+2}

theorem token_length (N : ℕ) (w : Stream) : (token N w).length=digits N := by simp [token,readPrefix]

theorem index_lt (N : ℕ) (w : Stream) : indexOf N w<2^digits N := by
  have h := BitXHeap.value_bound (token N w)
  rwa [token_length] at h

theorem options_exec (P : Engine) (N : ℕ) (pos : 0<N) (w : Stream) :
    Runs (options P) N (load N N.size) w (play P N w) := by
  have h := SampleWord.index (encode (digits N) N.size) (token N w) (by rw [BitXHeap.encode_length,token_length])
  rw [BitXHeap.encode_length] at h
  have a := (unitLink .clock).drawRun h (m:=load N N.size) (s:=load N (indexOf N w))
    (by intro i; rfl) (by intro i; rfl) (by intro i e; cases i <;> first | rfl | cases e)
  unfold play
  apply run_seq a (covers w _)
  rw [token_length]
  exact pick_exec P N _ pos _

end BitTape.Panel
#print axioms BitTape.Panel.options_exec
