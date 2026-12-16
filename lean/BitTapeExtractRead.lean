module

public import BitTapeArenaStore
public import BitTapeArenaOne
public import BitXHeapTree
public import BitXCodeNat

@[expose] public section

/-! Follow a linked word from logical register zero. At each non-null
node the left link gives the bit (non-null means true) and the right
link gives the next address. Both are physical table reads. -/
namespace BitTape.Extract
open Arena (L tally table field side readField once)
open BitXHeap (Valid Word)
open BitXHeap.Tree (Rep)
open BitXCode (T)
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
abbrev Stack := Arena.Stack 32
abbrev MachineState (l : ℕ) := BitXHeap.State 32 l

variable {l N : ℕ} (t : MachineState l) (o : Word)
def st (p d : ℕ) (u x y : L) : Store Stack Cell
  | .ptr j => tally (if j=0 then p else t.ptr j)
  | .status => tally d
  | .tmp => u
  | .index => x
  | .data => y
  | i => Arena.bank t o i

theorem st_zero : Arena.bank t o = st t o (t.ptr 0) 0 [] [] [] := by
  funext i
  cases i <;> try rfl
  case ptr j => by_cases h : j=0 <;> simp [st,Arena.bank,h]

def follow (j : Fin 32) (b : Bool) : Block Stack :=
  readField (side b) (.ptr 0) j (by nofun)
def bitRead : Block Stack := readField .left .status 0 (by nofun)
def save : Block Stack := once .tmp (fun v => .push (.bit (v .status).isSome))
def step := (bitRead.seq save).seq (follow 0 true)
def collect := step.loop (.ptr 0)

def cost (top n : ℕ) := n*(2*Arena.price top+5)+1
variable {t}
theorem follow_exec (v : Valid t N) (j : Fin 32) (b : Bool)
    {p d : ℕ} (hp : p ≤ t.top) (u x : L) :
    (follow j b).Exec (st t o p d u x [])
      (st t o ((t.mem (if j=0 then p else t.ptr j)).link b) d u x [])
      (Arena.price t.top) := by
  let i := if j=0 then p else t.ptr j
  have hi : i≤t.top := by unfold i;split;exact hp;exact v.ptr j
  apply (Arena.readField_exec (m:=st t o p d u x [])
    (s:=st t o ((t.mem i).link b) d u x []) (side b) (.ptr 0) j (by nofun)
    (field t.mem (side b)) hi rfl rfl rfl rfl
    (by simp [st,field,Arena.side_eq])
    (by
      intro k ne
      cases k <;> try rfl
      case ptr a =>
        have h : a≠0 := fun e => ne (e ▸ rfl)
        simp [st,h])).mono
  rw [show st t o p d u x [] (.ptr 0)=tally p from rfl,Arena.length_tally]
  unfold Arena.price
  nlinarith [Arena.bound v (side b),Arena.value_le v (side b) i hi]

theorem bitRead_exec (v : Valid t N) {p d : ℕ} (hp : p≤t.top) (hd : d≤t.top) (u x : L) :
    bitRead.Exec (st t o p d u x [])
      (st t o p ((t.mem p).link false) u x []) (Arena.price t.top) := by
  apply (Arena.readField_exec (m:=st t o p d u x [])
    (s:=st t o p ((t.mem p).link false) u x []) .left .status 0 (by nofun)
    (field t.mem .left) hp rfl rfl rfl rfl rfl
    (by intro k ne;cases k <;> first | rfl | cases (ne rfl))).mono
  rw [show st t o p d u x [] .status=tally d from rfl,Arena.length_tally]
  unfold Arena.price
  nlinarith [Arena.bound v .left,Arena.value_le v .left p hp]

theorem save_exec {b : Bool} {d : ℕ} (h : Rep t.mem t.top (T.bit b) d) (p : ℕ) (u x : L) :
    save.Exec (st t o p d u x []) (st t o p d (.bit b::u) x []) 1 := by
  apply Arena.once_exec
  · change Cell.bit (tally d).head?.isSome::u = .bit b::u
    cases b with
    | false => rw [Rep.zero h];rfl
    | true =>
      have pos := Rep.pos h
      cases d with
      | zero => omega
      | succ d => rfl
  · intro k ne
    cases k <;> first | rfl | cases (ne rfl)

theorem collect_exec (v : Valid t N) {p d : ℕ} {bs : Word}
    (h : Rep t.mem t.top (T.bits bs) p) (hd : d≤t.top) (u x : L) :
    ∃ e≤t.top, collect.Exec (st t o p d u x [])
      (st t o 0 e ((bits bs).reverse++u) x []) (cost t.top bs.length) := by
  induction bs generalizing p d u with
  | nil =>
    rw [Rep.zero h,List.length_nil,cost,Nat.zero_mul]
    exact ⟨d,hd,Block.exit step (i:=.ptr 0) (m:=st t o 0 d u x []) rfl⟩
  | cons b bs ih =>
    change Rep t.mem t.top (.pair (T.bit b) (T.bits bs)) p at h
    have a := bitRead_exec o v h.le hd u x
    have c := save_exec o h.left p u x
    have z := follow_exec o v 0 true (d:=(t.mem p).link false) h.le (.bit b::u) x
    obtain ⟨e,he,k⟩ := ih h.right h.left.le (.bit b::u)
    have nz : st t o p d u x [] (.ptr 0) ≠ [] := by
      intro bad
      change tally p=[] at bad
      have := congrArg List.length bad
      rw [Arena.length_tally,List.length_nil] at this
      exact h.pos.ne' this
    have g := ((a.seq c).seq z).iter nz k
    refine ⟨e,he,?_⟩
    rw [show bits (b::bs)=.bit b::bits bs by rfl,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons]
    exact g.mono (by unfold cost; rw [Nat.add_mul,Nat.one_mul];omega)

end BitTape.Extract
#print axioms BitTape.Extract.collect_exec
