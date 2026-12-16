module

public import BitTapePanelGuess

@[expose] public section

/-! Read the low candidate bits up to the input width, zero-extend
missing bits, and map anything other than a true bit to zero. Clear
the tail. The deterministic verifier accepts only proper divisors. -/
namespace BitTape.Quota
open BitTape.Compact (Stack bin setup)
open BitXHeap (Safe encode value verify)
open Arena (L)
set_option maxHeartbeats 1600000

def bit (x : Option Cell) := decide (x=some (.bit true))
def word : ℕ → L → List Bool
  | 0,_ => []
  | n+1,x => bit x.head? :: word n x.tail

@[simp] theorem length_word (n : ℕ) (x : L) : (word n x).length=n := by
  induction n generalizing x <;> simp [word, *]

theorem exact_word (xs : List Bool) : word xs.length (bits xs)=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change bit (some (.bit a)) :: word xs.length (bits xs)=_
    cases a <;> rw [ih] <;> rfl

inductive Phase where
  | take | discard | restore | done
  deriving DecidableEq
instance : Fintype Phase := ⟨{.take,.discard,.restore,.done},by intro q; cases q <;> simp⟩

def ops (x d y z : Cmd Cell) : Stack → Cmd Cell
  | .x => x
  | .d => d
  | .j => y
  | .f => z
  | _ => .stay

def clip : Rule Stack Cell Phase
  | .take,v =>
    match v .x with
    | some a => (.take,ops .pop .pop (.push a) (.push (.bit (bit (v .d)))))
    | none => (.discard,ops .stay .stay .stay .stay)
  | .discard,v =>
    match v .d with
    | some _ => (.discard,ops .stay .pop .stay .stay)
    | none => (.restore,ops .stay .stay .stay .stay)
  | .restore,v =>
    match v .j,v .f with
    | some a,some b => (.restore,ops (.push a) (.push b) .pop .pop)
    | _,_ => (.done,ops .stay .stay .stay .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stop : Stopped clip .done := fun _ => rfl
def st (x d y z : L) := setup x y z [] d []
abbrev Run := Runs clip

theorem clear (d y z : L) :
    Run .discard (st [] d y z) .restore (st [] [] y z) (d.length+1) := by
  induction d with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b d ih =>
    have a : Run .discard (st [] (b::d) y z) .discard (st [] d y z) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact (a.trans ih).mono (by simp;omega)

theorem scan (x d y z : L) : Run .take (st x d y z) .restore
    (st [] [] (x.reverse++y) ((bits (word x.length d)).reverse++z))
    (x.length+d.length+2) := by
  induction x generalizing d y z with
  | nil =>
    have a : Run .take (st [] d y z) .discard (st [] d y z) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact (a.trans (clear d y z)).mono (by simp;omega)
  | cons a x ih =>
    have h : Run .take (st (a::x) d y z) .take
        (st x d.tail (a::y) (.bit (bit d.head?)::z)) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,word,
      bits,List.map_cons]
    exact (h.trans (ih _ _ _)).mono (by simp only [List.length_tail];omega)

theorem restore (x d y z : L) (len : y.length=z.length) :
    Run .restore (st x d y z) .done (st (y.reverse++x) (z.reverse++d) [] []) (y.length+1) := by
  induction y generalizing x d z with
  | nil =>
    have : z=[] := List.length_eq_zero_iff.mp len.symm
    subst z
    exact .one rfl (by intro i;cases i <;> rfl)
  | cons a y ih =>
    cases z with
    | nil => simp at len
    | cons b z =>
      have h : Run .restore (st x d (a::y) (b::z)) .restore (st (a::x) (b::d) y z) 1 :=
        .one rfl (by intro i;cases i <;> rfl)
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      exact (h.trans (ih _ _ _ (by simpa using len))).mono (by omega)

def trim := (Sweep.identity Stack).call clip .take .done stop
def raw (N : ℕ) (d : L) := st (bin N) d [] []

theorem trim_exec (N : ℕ) (d : L) :
    trim.Exec (raw N d) (Panel.mid N (word N.size d) []) (2*N.size+d.length+3) := by
  have a := scan (bin N) d [] []
  simp only [List.append_nil,Compact.bin_len] at a
  have b := restore [] [] (bin N).reverse (bits (word N.size d)).reverse (by simp [bits])
  rw [List.reverse_reverse,List.reverse_reverse,List.append_nil,List.append_nil,
      List.length_reverse,Compact.bin_len] at b
  exact (Sweep.identity Stack).invoke stop ((a.trans b).mono (by omega))
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)

end BitTape.Quota
#print axioms BitTape.Quota.trim_exec
