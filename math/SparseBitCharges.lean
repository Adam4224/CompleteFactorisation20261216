module

public import SparseBitSeed
public import KalaiExactCoin

@[expose] public section

/-! Astra 6.2. Widths and operation counts for the executable binary
coefficient routines. A slot visits or writes a constant number of
binary coefficients. Counter and dimension bits are charged separately. -/
namespace SparseBitCharges
open SparseBitPolynomial SparseBitField SparseSolverField

theorem cancel_length (f : Word) (k j : ℕ) (a : Word) :
    (cancel f k j a).length=max a.length (j+f.length) := by
  simp [cancel,length_add,shift,scale]

def cancelSlots (f : Word) (k j : ℕ) (a : Word) : ℕ :=
  1+(k+j+1)+f.length+2*j+(a.length+j+f.length)

def reduceSlots (f : Word) (k : ℕ) : ℕ→Word→ℕ
  | 0,a => a.length+1
  | n+1,a => cancelSlots f k n a + reduceSlots f k n (cancel f k n a)

theorem reduce_slots (f : Word) (k n B : ℕ) (a : Word) (modulus : f.length≤k+1)
    (indices : k+n≤B) (data : a.length≤B) :
    reduceSlots f k n a≤(n+1)*(7*(B+1)) := by
  induction n generalizing a with
  | zero => simp only [reduceSlots,zero_add,one_mul]; omega
  | succ n ih =>
    have next : (cancel f k n a).length≤B := by
      rw [cancel_length,max_le_iff]
      exact ⟨data,by omega⟩
    have step : cancelSlots f k n a≤7*(B+1) := by
      unfold cancelSlots
      omega
    rw [reduceSlots,Nat.add_mul]
    simpa only [one_mul,add_comm] using Nat.add_le_add step (ih _ (by omega) next)

def mulSlots (b : Word) : Word→ℕ
  | [] => 1
  | _::as => mulSlots b as + 2*b.length+(mul as b).length+2

theorem mul_slots (a b : Word) :
    mulSlots b a≤1+a.length*(a.length+3*b.length+2) := by
  induction a with
  | nil => simp [mulSlots]
  | cons x xs ih =>
    have len := length_mul xs b
    simp only [mulSlots,List.length_cons]
    nlinarith only [ih,len]

theorem mulMod_slots (f : Word) (k : ℕ) (a b : Word)
    (modulus : f.length≤k+1) (left : a.length≤k) (right : b.length≤k) :
    let w := mul a b
    mulSlots b a+reduceSlots f k (w.length-k) w ≤
      1+k*(4*k+2)+(2*k+1)*(7*(2*k+1)) := by
  dsimp only
  let w := mul a b
  have len : w.length≤2*k := by
    have old := length_mul a b
    change w.length≤a.length+b.length at old
    omega
  have bin := mul_slots a b
  have bound : a.length*(a.length+3*b.length+2)≤k*(4*k+2) :=
    Nat.mul_le_mul left (by omega)
  have red := reduce_slots f k (w.length-k) (2*k) w modulus (by omega) len
  exact Nat.add_le_add (bin.trans (Nat.add_le_add_left bound _))
    (red.trans (Nat.mul_le_mul_right _ (by omega)))

theorem rem_length (a b : Word) : (SparseBitGcd.rem a b).length≤max a.length b.length := by
  unfold SparseBitGcd.rem
  split
  · exact le_max_left _ _
  · rename_i d hd
    have deg : (value b).degree=(d : WithBot ℕ) := (SparseBitGcd.degree_value b).symm.trans hd
    have short : d<b.length := by
      have fit := value_degree b
      rw [deg] at fit
      exact WithBot.coe_lt_coe.mp fit
    exact (reduce_length _ _ _ _).trans ((Nat.le_of_lt short).trans (le_max_right _ _))

theorem gcdLoop_width (n B : ℕ) (a b : Word) (ha : a.length≤B) (hb : b.length≤B) :
    (SparseBitGcd.gcdLoop n a b).length≤B := by
  induction n generalizing a b with
  | zero => exact hb
  | succ n ih =>
    unfold SparseBitGcd.gcdLoop
    split
    · exact hb
    · exact ih _ _ ((rem_length _ _).trans (max_le hb ha)) ha

def remSlots (a b : Word) : ℕ :=
  2*(b.length+1)+(match SparseBitGcd.degree? b with
    | none => 0
    | some d => reduceSlots (b.take (d+1)) d (a.length-d) a)

theorem rem_slots (B : ℕ) (a b : Word) (ha : a.length≤B) (hb : b.length≤B) :
    remSlots a b≤ 2*(B+1)+(B+1)*(7*(B+1)) := by
  unfold remSlots
  split
  · exact Nat.add_le_add (by omega) (Nat.zero_le _)
  · rename_i d hd
    have deg : (value b).degree=(d : WithBot ℕ) := (SparseBitGcd.degree_value b).symm.trans hd
    have short : d<b.length := by
      have fit := value_degree b
      rw [deg] at fit
      exact WithBot.coe_lt_coe.mp fit
    have modLen : (b.take (d+1)).length≤d+1 := by simp
    have red := reduce_slots (b.take (d+1)) d (a.length-d) B a modLen (by omega) ha
    exact Nat.add_le_add (by omega) (red.trans (Nat.mul_le_mul_right _ (by omega)))

def gcdSlots : ℕ→Word→Word→ℕ
  | 0,_,_ => 1
  | n+1,a,b => if isZero a then a.length+1 else
    a.length+1+remSlots b a+gcdSlots n (SparseBitGcd.rem b a) a

theorem gcd_slots (n B : ℕ) (a b : Word) (ha : a.length≤B) (hb : b.length≤B) :
    gcdSlots n a b≤1+n*(3*(B+1)+(B+1)*(7*(B+1))) := by
  induction n generalizing a b with
  | zero => simp [gcdSlots]
  | succ n ih =>
    have sub := ih (SparseBitGcd.rem b a) a ((rem_length _ _).trans (max_le hb ha)) ha
    have step := rem_slots B b a hb ha
    rw [gcdSlots]
    split
    · calc
        _ ≤ 1+(3*(B+1)+(B+1)*(7*(B+1))) := by omega
        _ ≤ _ := Nat.add_le_add_left
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) _
    · rw [Nat.add_mul,one_mul]
      omega

theorem candidate_slots (M : ℕ) (pos : 0<M) :
    (SparseBitSeed.candidates (width M)).length<128*M^2 := by
  have hpos : 0<64*M^2 := by positivity
  have hq := KalaiExactCoin.block_bounds (64*M^2) hpos
  rw [SparseBitSeed.candidate_length]
  change 2^(width M)<128*M^2
  change _ ∧ 2^(width M)<2*(64*M^2) at hq
  have twice : 128*M^2=2*(64*M^2) := by ring
  exact twice ▸ hq.2

end SparseBitCharges
#print axioms SparseBitCharges.mulMod_slots
#print axioms SparseBitCharges.candidate_slots
