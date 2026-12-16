module

public import BitFlagEvaluation
public import BitFlagAtom

@[expose] public section

/-! Astra 6.2. Bounds for integer products and partial sums in the actual form evaluation. -/
namespace BitFlagHeight
set_option autoImplicit false
set_option maxHeartbeats 1600000

def coefficient {d : ℕ} (F : FieldIncidences.Form d) :=
  (List.finRange (d+1)).foldr (fun i w=>max (F i).natAbs w) 1

theorem co_max {d : ℕ} (F : FieldIncidences.Form d) (i : Fin (d+1)) : (F i).natAbs≤coefficient F := by
  have each (is : List (Fin (d+1))) (hit : i∈is) : (F i).natAbs≤ is.foldr (fun j w=>max (F j).natAbs w) 1 := by
    induction is with
    | nil => simp at hit
    | cons j tl ih =>
      rcases List.mem_cons.mp hit with eq|mem
      · subst j; exact le_max_left _ _
      · exact (ih mem).trans (le_max_right _ _)
  exact each _ (List.mem_finRange i)

def magnitude (d c v : ℕ) := (d+1)*c*v^d
def width (d c v : ℕ) := (d+1).size+c.size+d*v.size+1

theorem bit_width (d c v : ℕ) : (magnitude d c v).size≤width d c v := by
  have mult := Nat.mul_le_mul (Nat.lt_size_self (d+1)).le (Nat.lt_size_self c).le
  have total := Nat.mul_le_mul mult (Nat.pow_le_pow_left (Nat.lt_size_self v).le d)
  apply Nat.size_le.mpr
  unfold magnitude width
  have eq : 2^(d+1).size*2^c.size*(2^v.size)^d=2^((d+1).size+c.size+d*v.size) := by
    rw [←pow_add,←pow_mul,←pow_add,Nat.mul_comm v.size d]
  rw [eq] at total
  exact total.trans_lt (by rw [pow_succ]; have p := Nat.two_pow_pos ((d+1).size+c.size+d*v.size); omega)

theorem partial_width {d : ℕ} (F : FieldIncidences.Form d) (v : ℕ×ℕ) (cs V : ℕ)
    (hf : ∀i,(F i).natAbs≤cs) (hx : v.1≤V) (hy : v.2≤V) (is : List (Fin (d+1))) (len : is.length≤d+1) :
    ((is.map (BitFlagEvaluation.term F v)).sum).natAbs.size≤width d cs V := by
  have h := BitFlagEvaluation.partial_bound F v cs V hf hx hy is
  apply (Nat.size_le_size (h.trans (Nat.mul_le_mul_right _ len))).trans
  simpa only [magnitude,Nat.mul_assoc] using bit_width d cs V

theorem power_width (d V a n : ℕ) (av : a≤V) (fit : n≤d) (pos : 0<V) :
    (a^n).size≤width d 1 V := by
  have h := (Nat.pow_le_pow_left av n).trans (Nat.pow_le_pow_right pos fit)
  have h' : a^n≤magnitude d 1 V := by
    unfold magnitude; rw [Nat.mul_one]; exact h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))
  exact (Nat.size_le_size h').trans (bit_width d 1 V)

end BitFlagHeight
set_option linter.hashCommand false in
#print axioms BitFlagHeight.partial_width
