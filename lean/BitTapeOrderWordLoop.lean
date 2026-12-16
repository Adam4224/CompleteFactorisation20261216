module

public import BitTapeOrderWordPair

@[expose] public section

/-! Prefix-only charging of scalar streams. Tail accounts for an
accumulating loop followed by one final reverse transfer. -/
namespace BitTape.Order.Stream
open LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Add (term Port)


variable {I : Type}

def Tail (P Q : Block I) (i : I) (m s : Store I Cell) (n : ℕ) : Prop :=
  ∃ t j k, (P.loop i).Exec m t j ∧ Q.Exec t s k ∧ j+1+k ≤ n

namespace Tail
variable {P Q : Block I} {i : I} {m s v : Store I Cell} {n a b : ℕ}

theorem exec (h : Tail P Q i m s n) : ((P.loop i).seq Q).Exec m s n := by
  obtain ⟨_,_,_,h,g,r⟩ := h
  exact (h.seq g).mono r

theorem exit (test : m i = []) (h : Q.Exec m s a) (le : a+2 ≤ n) :
    Tail P Q i m s n :=
  ⟨m,1,a,Block.exit P test,h,by omega⟩

theorem iter (test : m i ≠ []) (h : P.Exec m v a) (g : Tail P Q i v s b)
    (le : a+2+b ≤ n) : Tail P Q i m s n := by
  obtain ⟨t,j,k,h',g',r⟩ := g
  exact ⟨t,_,k,h.iter test h',g',by omega⟩

end Tail

theorem coeff_length {P : Block Port} {x y z : ℤ} {n : ℕ}
    (h : P.Exec (Add.bank (term x) (term y) []) (Add.bank (term x) (term y) (term z)) n) :
    width z ≤ n := by
  have l := h.length .out
  change (term z).length ≤ 0 + n at l
  simpa [width] using l

def addEnd := (pour.subcall (Shift.action (.turn false))).seq (unwind.subcall (Shift.action (.turn false)))

theorem addEnd_exec (a b u : L) (e : alive a b = []) :
    addEnd.Exec (waiting a b u) (st [] (u.reverse++a++b) [] [] [] [] [] [])
      (2*a.length+u.length+3) := by
  let t := st [] b [] [] [] [] (a.reverse++u) []
  let s := st [] ((a.reverse++u).reverse++b) [] [] [] [] [] []
  unfold waiting
  rw [e]
  have pouring := pour.subrun (m:=st a b [] [] [] [] u []) (s:=t)
    (Shift.turn_exec a u [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i h; cases i <;> cases h <;> rfl)
  have unwind' := unwind.subrun (m:=t) (s:=s) (Shift.turn_exec (a.reverse++u) b [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i h; cases i <;> cases h <;> rfl)
  have h := pouring.seq unwind'
  simp only [s,List.reverse_append,List.reverse_reverse,List.length_append,List.length_reverse] at h
  exact h.mono (by omega)

def scaleEnd := (restore.subcall (Shift.action (.turn false))).seq (product.subcall (Shift.action (.turn false)))

theorem scaleEnd_exec (x s u : L) :
    scaleEnd.Exec (st [] [] x [] [] s u []) (st u.reverse s.reverse x [] [] [] [] [])
      (s.length+u.length+3) := by
  let t := st [] (s.reverse++[]) x [] [] [] u []
  let v := st (u.reverse++[]) (s.reverse++[]) x [] [] [] [] []
  have a := restore.subrun (m:=st [] [] x [] [] s u []) (s:=t)
    (Shift.turn_exec s [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i h; cases i <;> cases h <;> rfl)
  have b := product.subrun (m:=t) (s:=v) (Shift.turn_exec u [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i h; cases i <;> cases h <;> rfl)
  have h := a.seq b
  simp only [v,List.append_nil] at h
  exact h.mono (by omega)

def AddSpec (P : Block Port) : Prop :=
  ∀ (A : ℕ) (x y : ℤ), ∃ n, P.Exec (Add.bank (term x) (term y) [])
    (Add.bank (term x) (term y) (term (x+y))) n ∧ 2*n ≤ addTicks A x y

theorem add_base (A : ℕ) (x y : ℤ) :
    16*(width x+width y+1) ≤ addTicks A x y :=
  Nat.mul_le_mul_right _ (by omega)

theorem mul_base (A : ℕ) (x y : ℤ) :
    16*(width x+width y+1) ≤ mulTicks A x y := by
  unfold mulTicks
  rw [mul_assoc (16*(A+1))]
  exact Nat.mul_le_mul (by omega) (by ring_nf; omega)

theorem add_tail {P : Block Port} (hp : AddSpec P) (A : ℕ) (p q : Word) (u : L) :
    Tail (addPair P) addEnd .go (waiting (word p) (word q) u)
      (st [] (u.reverse++word (addRun A p q).1) [] [] [] [] [] [])
      (2*(addRun A p q).2+2*(word p).length+u.length+5) := by
  induction p generalizing q u with
  | nil =>
    have h := addEnd_exec [] (word q) u rfl
    simp only [List.append_nil,List.length_nil] at h
    apply Tail.exit rfl h
    omega
  | cons x p ih =>
    cases q with
    | nil =>
      have h := addEnd_exec (word (x::p)) [] u rfl
      simp only [List.append_nil] at h
      apply Tail.exit rfl h
      omega
    | cons y q =>
      obtain ⟨n,op,le⟩ := hp A x y
      have w := coeff_length op
      have d := add_base A x y
      have body := addPair_exec op (word p) (word q) u
      have tail := ih q ((record (x+y)).reverse++u)
      simp only [List.reverse_append,List.reverse_reverse,List.append_assoc] at tail
      simp only [addRun,word_cons]
      apply Tail.iter (by intro e; cases e) body tail
      simp only [List.length_append,List.length_reverse,record_length]
      have wx : 0 < width x := Nat.succ_pos _
      have wy : 0 < width y := Nat.succ_pos _
      omega

theorem scale_tail (A : ℕ) (x : ℤ) (q : Word) (s u : L) :
    Tail (pair Mul.block true) scaleEnd .b (st [] (word q) (term x) [] [] s u [])
      (st (u.reverse++word (scaleRun A x q).1) (s.reverse++word q) (term x) [] [] [] [] [])
      (2*(scaleRun A x q).2+s.length+u.length+5) := by
  induction q generalizing s u with
  | nil =>
    simp only [scaleRun,word_nil,List.append_nil]
    exact Tail.exit rfl (scaleEnd_exec _ _ _) (by omega)
  | cons y q ih =>
    have op := Mul.exec x y
    have le := Mul.price_le A x y
    have w := coeff_length op
    have d := mul_base A x y
    have body := pair_exec op true [] (word q) s u []
    have tail := ih ((record y).reverse++s) ((record (x*y)).reverse++u)
    simp only [List.reverse_append,List.reverse_reverse,List.append_assoc] at tail
    simp only [scaleRun,signed_value,word_cons]
    apply Tail.iter (by intro e; cases e) body tail
    simp only [List.length_append,List.length_reverse,record_length]
    have : 0 < width y := Nat.succ_pos _
    omega

end BitTape.Order.Stream
#print axioms BitTape.Order.Stream.scale_tail
#print axioms BitTape.Order.Stream.add_tail
