module

public import BitTapeExtractRead

@[expose] public section

/-! Physically reverse each buffer into a free public tape. The first
word goes into the index, leaving the data port free for further table
reads. The second goes into data after the last such read. -/
namespace BitTape.Extract
open Arena (L)
open BitXHeap (Valid Word)
open BitXHeap.Tree (Rep)
open BitXCode (T)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
variable {l N : ℕ} {t : MachineState l} (o : Word)

def cmd (b : Bool) (c : Cell) : Stack → Cmd Cell
  | .tmp => .pop
  | .index => if b then .stay else .push c
  | .data => if b then .push c else .stay
  | _ => .stay

def rule (b : Bool) : Rule Stack Cell Bool
  | true,_ => (true,fun _ => .stay)
  | false,v =>
    match v .tmp with
    | some c => (false,cmd b c)
    | none => (true,fun _ => .stay)

def send (b : Bool) := (Sweep.identity _).call (rule b) false true (fun _ => rfl)

theorem transfer (t : MachineState l) (b : Bool) (d : ℕ) (u x y : L) :
    Runs (rule b) false (st t o 0 d u x y)
      true (st t o 0 d [] (if b then x else u.reverse++x) (if b then u.reverse++y else y))
      (u.length+1) := by
  induction u generalizing x y with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,ite_self]
    exact .one rfl (by intro k;cases k <;> rfl)
  | cons c u ih =>
    have h : Runs (rule b) false (st t o 0 d (c::u) x y)
        false (st t o 0 d u (if b then x else c::x) (if b then c::y else y)) 1 :=
      .one rfl (by intro k;cases k <;> cases b <;> rfl)
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.append_assoc,List.singleton_append]
    cases b
    · exact (h.trans (ih (c::x) y)).mono (by omega)
    · exact (h.trans (ih x (c::y))).mono (by omega)

theorem send_exec (t : MachineState l) (b : Bool) (d : ℕ) (u x : L) :
    (send b).Exec (st t o 0 d u.reverse x [])
      (st t o 0 d [] (if b then x else u++x) (if b then u else [])) (u.length+1) := by
  have h := transfer o t b d u.reverse x []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  exact (Sweep.identity Stack).invoke (fun _ => rfl) h (fun _ => rfl)
    (fun _ => rfl) (by intro j e; cases e)

def word (b : Bool) := ((follow 4 b).seq collect).seq (send b)
def wordPrice (top n : ℕ) := Arena.price top+1+cost top n+1+(n+1)

theorem word_exec (v : Valid t N) (b : Bool) {p d : ℕ} {bs : Word}
    (h : Rep t.mem t.top (T.bits bs) ((t.mem (t.ptr 4)).link b))
    (hp : p≤t.top) (hd : d≤t.top) (x : L) :
    ∃ e≤t.top, (word b).Exec (st t o p d [] x [])
      (st t o 0 e [] (if b then x else bits bs++x) (if b then bits bs else []))
      (wordPrice t.top bs.length) := by
  have a := follow_exec o v 4 b (d:=d) hp [] x
  obtain ⟨e,le,c⟩ := collect_exec o v h hd [] x
  rw [List.append_nil] at c
  have r := send_exec o t b e (bits bs) x
  rw [show (bits bs).length = bs.length from List.length_map Cell.bit] at r
  exact ⟨e,le,(a.seq c).seq r⟩

def body := (word false).seq (word true)
def bodyPrice (top a b : ℕ) := wordPrice top a + 1 + wordPrice top b

theorem both (v : Valid t N) {xs ys : Word}
    (h : Rep t.mem t.top (.pair (T.bits xs) (T.bits ys)) (t.ptr 4)) :
    ∃ d≤t.top, body.Exec (Arena.bank t o)
      (st t o 0 d [] (bits xs) (bits ys)) (bodyPrice t.top xs.length ys.length) := by
  obtain ⟨a,ha,left⟩ := word_exec o v false h.left (v.ptr 0) (Nat.zero_le _) []
  simp only [Bool.false_eq_true,ite_false,List.append_nil] at left
  obtain ⟨b,hb,right⟩ := word_exec o v true h.right (Nat.zero_le _) ha (bits xs)
  rw [st_zero]
  exact ⟨b,hb,left.seq right⟩

end BitTape.Extract
#print axioms BitTape.Extract.both
