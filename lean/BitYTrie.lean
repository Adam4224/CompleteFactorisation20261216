module

public import BitXHeapEval
public import BitXData

@[expose] public section

/-!
Persistent binary tries for the fixed tree evaluator. The payload at a
node handles the empty suffix. Its two descendants handle the next bit.
A missing subtree is nil, on which both projections return nil. In
particular the key zero and every proper prefix of a key have their own
payload positions. Only the selected path is copied on a write.
-/
namespace BitYTrie
open BitXCode BitXHeap BitXHeap.Tree

def readWord (t : T) : Word → T
  | [] => t.left
  | false :: bs => readWord t.right.left bs
  | true :: bs => readWord t.right.right bs

def writeWord (t : T) (key : Word) (v : T) : T :=
  match key with
  | [] => .pair v t.right
  | false :: bs => .pair t.left (.pair (writeWord t.right.left bs v) t.right.right)
  | true :: bs => .pair t.left (.pair t.right.left (writeWord t.right.right bs v))

@[simp] theorem readWord_nil (key : Word) : readWord .nil key = .nil := by
  induction key with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih

theorem readWord_writeWord (t : T) (key : Word) (v : T) (query : Word) :
    readWord (writeWord t key v) query = if query = key then v else readWord t query := by
  induction key generalizing t query with
  | nil =>
    cases query with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  | cons b bs ih =>
    cases query with
    | nil => cases b <;> rfl
    | cons c cs =>
      cases b <;> cases c <;> simp [writeWord,readWord,T.left,T.right,ih]

def key (i : ℕ) : Word := encode i.size i

@[simp] theorem key_length (i : ℕ) : (key i).length = i.size := encode_length _ _
@[simp] theorem key_value (i : ℕ) : value (key i) = i := value_encode (Nat.lt_size_self i)
theorem key_injective : Function.Injective key := Function.LeftInverse.injective key_value

def read (t : T) (i : ℕ) : T := readWord t (key i)
def write (t : T) (i : ℕ) (v : T) : T := writeWord t (key i) v

@[simp] theorem read_nil (i : ℕ) : read .nil i = .nil := readWord_nil _
theorem read_write (t : T) (i : ℕ) (v : T) (j : ℕ) :
    read (write t i v) j = if j = i then v else read t j := by
  simp only [read,write,readWord_writeWord,key_injective.eq_iff]

@[simp] theorem read_write_same (t : T) (i : ℕ) (v : T) : read (write t i v) i = v :=
  by rw [read_write, ite_eq_left rfl]

theorem read_write_other (t : T) {i j : ℕ} (h : j ≠ i) (v : T) :
    read (write t i v) j = read t j := by rw [read_write, ite_eq_right h]

/-- The argument is the pair of a trie and a low-bit-first key. -/
def readBody : T :=
  let t := T.fst .arg
  let k := T.snd .arg
  let down (child : T) := T.app .self (.mk child (.snd k))
  .branch k (.fst t) (.branch (.fst k)
    (down (.fst (.snd t))) (down (.snd (.snd t))))

/-- The argument is a trie paired with a key-payload pair. -/
def writeBody : T :=
  let t := T.fst .arg
  let k := T.fst (.snd .arg)
  let v := T.snd (.snd .arg)
  let a := T.fst (.snd t)
  let b := T.snd (.snd t)
  let down (child : T) := T.app .self (.mk child (.mk (.snd k) v))
  .branch k (.mk v (.snd t)) (.branch (.fst k)
    (.mk (.fst t) (.mk (down a) b))
    (.mk (.fst t) (.mk a (down b))))

def readCode : T := .app (.lam readBody) .env
def writeCode : T := .app (.lam writeBody) .env

theorem read_body (t : T) (bs : Word) (cap : T) :
    Counted readBody (.pair (.pair t (.bits bs)) (.pair readBody cap))
      (readWord t bs) (22 * bs.length + 8) := by
  induction bs generalizing t with
  | nil => exact .no (i := 3) (j := 4) (.snd (.fst .env)) (.fst (.fst (.fst .env)))
  | cons b bs ih =>
    rw [List.length_cons,show 22*(bs.length+1)+8=3+(4+(2+10+(22*bs.length+8)+1)+1)+1 by omega]
    cases b
    · exact .yes (.snd (.fst .env)) (.no (.fst (.snd (.fst .env)))
        (.app (.snd .env) (.mk (.fst (.snd (.fst (.fst .env)))) (.snd (.snd (.fst .env))))
          (ih t.right.left)))
    · exact .yes (.snd (.fst .env)) (.yes (.fst (.snd (.fst .env)))
        (.app (.snd .env) (.mk (.snd (.snd (.fst (.fst .env)))) (.snd (.snd (.fst .env))))
          (ih t.right.right)))

theorem write_body (t : T) (bs : Word) (v cap : T) :
    Counted writeBody (.pair (.pair t (.pair (.bits bs) v)) (.pair writeBody cap))
      (writeWord t bs v) (41 * bs.length + 14) := by
  induction bs generalizing t with
  | nil =>
    exact .no (i := 4) (j := 9) (.fst (.snd (.fst .env)))
      (.mk (.snd (.snd (.fst .env))) (.snd (.fst (.fst .env))))
  | cons b bs ih =>
    rw [List.length_cons]
    cases b
    · rw [show 41*(bs.length+1)+14=4+(5+(4+((2+16+(41*bs.length+14)+1)+5+1)+1)+1)+1 by omega]
      exact .yes (.fst (.snd (.fst .env))) (.no (.fst (.fst (.snd (.fst .env))))
        (.mk (.fst (.fst (.fst .env))) (.mk (j := 5)
          (.app (.snd .env) (.mk (.fst (.snd (.fst (.fst .env))))
            (.mk (.snd (.fst (.snd (.fst .env)))) (.snd (.snd (.fst .env)))))
            (ih t.right.left))
          (.snd (.snd (.fst (.fst .env)))))))
    · rw [show 41*(bs.length+1)+14=4+(5+(4+(5+(2+16+(41*bs.length+14)+1)+1)+1)+1)+1 by omega]
      exact .yes (.fst (.snd (.fst .env))) (.yes (.fst (.fst (.snd (.fst .env))))
        (.mk (.fst (.fst (.fst .env))) (.mk
          (.fst (.snd (.fst (.fst .env))))
          (.app (.snd .env) (.mk (.snd (.snd (.fst (.fst .env))))
            (.mk (.snd (.fst (.snd (.fst .env)))) (.snd (.snd (.fst .env)))))
            (ih t.right.right)))))

theorem read_app {arg ρ t : T} {i n : ℕ}
    (a : Counted arg ρ (.pair t (num i)) n) :
    Counted (.app (.lam readBody) arg) ρ (read t i) (n + 22*i.size + 10) := by
  have h := read_body t (key i) ρ
  rw [key_length] at h
  rw [show n + 22*i.size + 10 = 1+n+(22*i.size+8)+1 by omega]
  exact .app .lam a h

theorem write_app {arg ρ t v : T} {i n : ℕ}
    (a : Counted arg ρ (.pair t (.pair (num i) v)) n) :
    Counted (.app (.lam writeBody) arg) ρ (write t i v) (n + 41*i.size + 16) := by
  have h := write_body t (key i) v ρ
  rw [key_length] at h
  rw [show n + 41*i.size + 16 = 1+n+(41*i.size+14)+1 by omega]
  exact .app .lam a h

theorem read_counted (t : T) (i : ℕ) :
    Counted readCode (.pair t (num i)) (read t i) (22*i.size + 11) := by
  rw [show 22*i.size + 11 = 1 + 22*i.size + 10 by omega]
  exact read_app .env

theorem write_counted (t : T) (i : ℕ) (v : T) :
    Counted writeCode (.pair t (.pair (num i) v)) (write t i v) (41*i.size + 17) := by
  rw [show 41*i.size + 17 = 1 + 41*i.size + 16 by omega]
  exact write_app .env

end BitYTrie

set_option linter.hashCommand false in
#print axioms BitYTrie.read_write
set_option linter.hashCommand false in
#print axioms BitYTrie.write_counted
