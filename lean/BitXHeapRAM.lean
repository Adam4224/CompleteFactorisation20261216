module

public import BitXHeap

@[expose] public section

/-!
A slot uses a tag and two fixed-width pointers. Round its capacity to a power
of two. Thus constructing a physical address concatenates a low-endian
offset with the pointer and never needs a product of two binary integers.
`value` applied to an address is the interpretation of the address register
by the bit-cell RAM. The realized layout is compact even at small inputs.
-/
namespace BitXHeap
set_option autoImplicit false

abbrev RAM := ℕ → Bool

def slot (w : ℕ) : ℕ := 2*w + 1
def stride (w : ℕ) : ℕ := 2 ^ (slot w).size

theorem stride_le (w : ℕ) : stride w ≤ 2 * slot w := by
  have h := (Nat.size_pos (n := slot w)).mpr (by unfold slot; omega)
  have lt : (slot w).size - 1 < (slot w).size := by omega
  have le := Nat.lt_size.mp lt
  unfold stride
  conv_lhs => rw [show (slot w).size = (slot w).size - 1 + 1 by omega, pow_succ]
  omega

theorem offset_width (w : ℕ) : (slot w).size ≤ 2*w+1 :=
  Nat.size_le.mpr Nat.lt_two_pow_self

def addr (w : ℕ) (a : Word) (i : ℕ) : ℕ :=
  value (encode (slot w).size i ++ a)

theorem addr_eq {w i : ℕ} (h : i < slot w) (a : Word) :
    addr w a i = i + stride w * value a := by
  rw [addr,value_append,encode_length,value_encode (h.trans (Nat.lt_size_self _))]
  rfl

theorem addr_end {w i : ℕ} {a : Word} (h : i < slot w) :
    addr w a i < stride w * (value a + 1) := by
  have cap : i < stride w := h.trans (Nat.lt_size_self _)
  rw [addr_eq h,Nat.mul_succ]
  omega

theorem addr_width {w : ℕ} {a : Word} (h : a.length = w) (i : ℕ) :
    (addr w a i).size ≤ 3*w + 1 := by
  apply Nat.size_le.mpr
  apply (value_bound _).trans_le
  apply Nat.pow_le_pow_right (by decide)
  rw [List.length_append, encode_length, h]
  have := offset_width w
  omega

def keys (w : ℕ) (a : Word) : List ℕ := (List.range (slot w)).map (addr w a)

@[simp] theorem keys_length (w : ℕ) (a : Word) : (keys w a).length = slot w := by simp [keys]

theorem keys_nodup (w : ℕ) (a : Word) : (keys w a).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj
  rw [addr_eq (List.mem_range.mp hi),addr_eq (List.mem_range.mp hj)]
  exact Nat.add_right_cancel

theorem keys_disjoint {w : ℕ} {a b : Word} (hne : value a ≠ value b) :
    ∀ i ∈ keys w a, i ∉ keys w b := by
  intro i hi hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp hj
  have xend := addr_end (a := a) (List.mem_range.mp hx)
  have yend := addr_end (a := b) (List.mem_range.mp hy)
  rcases lt_or_gt_of_ne hne with h|h
  · have cmp := Nat.mul_le_mul_left (stride w) h
    rw [← eq,addr_eq (List.mem_range.mp hy)] at xend
    exact (not_lt.mpr (Nat.le_add_left _ _)) (xend.trans_le cmp)
  · have cmp := Nat.mul_le_mul_left (stride w) h
    rw [eq,addr_eq (List.mem_range.mp hx)] at yend
    exact (not_lt.mpr (Nat.le_add_left _ _)) (yend.trans_le cmp)

/-- One binary index register, incremented between consecutive offsets. -/
def counter : ℕ → Word → List Word
  | 0,_ => []
  | n+1,x => x :: counter n (inc x)

theorem counter_eq {j n u : ℕ} (h : j + n < 2^u) :
    counter n (encode u j) = (List.range' j n).map (encode u) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [counter,List.range'_succ,List.map_cons,inc_encode (by omega),ih (by omega)]

theorem keys_counter (w : ℕ) (a : Word) :
    keys w a = (counter (slot w) (encode (slot w).size 0)).map (fun x => value (x ++ a)) := by
  rw [counter_eq (by rw [Nat.zero_add]; exact Nat.lt_size_self _),List.map_map,
    keys, List.range_eq_range']
  rfl

def write : List ℕ → Word → RAM → RAM
  | [],_,m => m
  | _,[],m => m
  | i :: is,b :: bs,m => write is bs (Function.update m i b)

theorem write_else {i : ℕ} {is : List ℕ} (h : i ∉ is) (bs : Word) (m : RAM) :
    write is bs m i = m i := by
  induction is generalizing bs m with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at h
    cases bs with
    | nil => rfl
    | cons b bs => rw [write,ih h.2,Function.update_of_ne h.1]

theorem read_write {is : List ℕ} (h : is.Nodup) {bs : Word} (len : bs.length = is.length)
    (m : RAM) : is.map (write is bs m) = bs := by
  induction is generalizing bs m with
  | nil => simp only [List.length_nil, List.length_eq_zero_iff] at len
           subst bs; rfl
  | cons j js ih =>
    obtain ⟨notmem,dup⟩ := List.nodup_cons.mp h
    cases bs with
    | nil => simp at len
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [write,List.map_cons,write_else notmem,Function.update_self,ih dup len]

def pack (n : Node Word) : Word := n.bit :: (n.link false ++ n.link true)

def unpack (w : ℕ) (x : Word) : Node Word :=
  ⟨x.headD false,fun b => if b then x.tail.drop w else x.tail.take w⟩

def coded (w : ℕ) (n : Node ℕ) : Node Word := ⟨n.bit,fun b => encode w (n.link b)⟩

@[simp] theorem pack_length (w : ℕ) (n : Node ℕ) :
    (pack (coded w n)).length = slot w := by simp [slot,pack,coded,two_mul]

theorem unpack_pack (w : ℕ) (n : Node ℕ) : unpack w (pack (coded w n)) = coded w n := by
  simp only [pack,coded,unpack,List.headD_cons,List.tail_cons]
  congr 1
  funext b
  cases b <;> simp

def load (w : ℕ) (m : RAM) (a : Word) : Node Word := unpack w ((keys w a).map m)

def save (w : ℕ) (m : RAM) (a : Word) (n : Node Word) : RAM :=
  write (keys w a) (pack n) m

theorem load_save (w : ℕ) (m : RAM) (a : Word) (n : Node ℕ) :
    load w (save w m a (coded w n)) a = coded w n := by
  rw [load,save,read_write (keys_nodup w a) (by simp),unpack_pack]

theorem load_else {w : ℕ} {a b : Word} (ne : value a ≠ value b) (m : RAM) (n : Node Word) :
    load w (save w m b n) a = load w m a := by
  apply congrArg (unpack w)
  apply List.map_congr_left
  intro i hi
  exact write_else (keys_disjoint ne i hi) _ _

/-- Every allocated slot is faithfully represented. Untouched cells are
unconstrained. In particular entry requires no clearing pass over the cap. -/
def Represents (w : ℕ) (m : RAM) (t : ℕ) (h : Heap) : Prop :=
  ∀ a ≤ t, load w m (encode w a) = coded w (h a)

theorem Represents.save {w : ℕ} {m : RAM} {t : ℕ} {h : Heap} (rep : Represents w m t h)
    {a : ℕ} (ha : a < 2 ^ w) (ht : t < 2^w) (n : Node ℕ) :
    Represents w (BitXHeap.save w m (encode w a) (coded w n)) t (Function.update h a n) := by
  intro i hi
  by_cases e : i = a
  · subst i; rw [Function.update_self,load_save]
  · rw [Function.update_of_ne e,load_else (by rw [value_encode (hi.trans_lt ht),value_encode ha]; exact e),
      rep i hi]

theorem Represents.succ {w : ℕ} {m : RAM} {t : ℕ} {h : Heap} (rep : Represents w m t h)
    (ht : t+1 < 2^w) (n : Node ℕ) :
    Represents w (BitXHeap.save w m (encode w (t+1)) (coded w n)) (t+1)
      (Function.update h (t+1) n) := by
  intro i hi
  by_cases e : i = t+1
  · subst i; rw [Function.update_self,load_save]
  · exact rep.save ht (by omega) n i (by omega)

end BitXHeap
