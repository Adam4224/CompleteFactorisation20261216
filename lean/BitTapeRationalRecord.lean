module

public import BitTapeRationalRead

@[expose] public section

namespace BitTape.Rational
open BitTape.Reduce (L header row row_form output_eq)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code grouped)
open FifthSignedSourceWord (RationalKey)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 11000
variable {N w d : ℕ} {a : Entry} {xs : List Entry}


namespace Read
theorem half_fit {m : ℕ} (fit : m < 2^d) : m/2 < 2^(d-1) := by
  cases d with
  | zero => simp at *; omega
  | succ d => rw [pow_succ] at fit; simp only [Nat.succ_sub_one]; omega

theorem split {m : ℕ} (fit : m < 2^d) (s b n : L) :
    Runs rule .first (bank (bits (encode d m)++ .last::s) b [] n [] [] [])
      .done (bank s b (num (d-1) (m/2)) n [.bit (decide (m%2=1))] [.bit (decide (0<m/2))] [])
      (2*d+2) := by
  cases d with
  | zero =>
    have : m=0 := by simpa using fit
    subst m
    exact (Runs.one rfl (by intro i;cases i <;> rfl)).mono (by decide)
  | succ d =>
    let z := encode d (m/2)
    let o : L := [.bit (decide (m%2=1))]
    have g := take z s b n o [] false
    have h : value z=m/2 := value_encode (half_fit fit)
    rw [Bool.false_or,h,List.append_nil] at g
    have u := g.trans (send _ _ _ _ _ _ [])
    rw [List.reverse_reverse,List.append_nil] at u
    rw [Nat.succ_sub_one,num,low_eq]
    apply ((Runs.one rfl (by intro i;cases i <;> rfl)).trans u).mono
    simp [z,bits];omega

theorem labels (w k n y : ℕ) (neg : Bool) (s : L) :
    Runs rule .head (start (header w k++(bits (label (neg::high y n))++s)))
      .first (bank s (num n y) [] [.bit neg] [] [] []) (w+2*n+5) := by
  let t := bits (label (neg::high y n))++s
  have x := discard (high k w) t
  have a : Runs rule .head (start (header w k++t)) .head
      (start (bits (high k w) ++ .sep::t)) 1 := by
    rw [header,List.cons_append,List.append_assoc,List.singleton_append]
    exact .one rfl (by intro i;cases i <;> rfl)
  have c : Runs rule .tag (start t) .sign
      (start (.bit neg::(bits (label (high y n))++s))) 1 :=
    .one rfl (by intro i;cases i <;> rfl)
  have h := readLabel (high y n) s [] [.bit neg]
  have eq : (bits (high y n)).reverse=num n y := by simp [bits,num,high,List.map_reverse]
  rw [eq,List.append_nil] at h
  apply (((a.trans x).trans c).trans ((Runs.one rfl (by intro i;cases i <;> rfl)).trans h)).mono
  simp [high,low];omega

def price (w d n : ℕ) := w+2*n+5+(2*d+2)

def loaded (r : RationalKey → ZMod N) (d : ℕ) (a : Entry) (s : L) :=
  bank s (num N.size (r a.1).val) (num (d-1) (a.2.natAbs/2)) [.bit (negative a.1)]
    [.bit (decide (a.2%2 ≠ 0))] [.bit (decide (0<a.2.natAbs/2))] []

theorem run (r : RationalKey → ZMod N) (h : a.2.natAbs < 2^d) (w : ℕ) (s : L) :
    Runs rule .head (start (row w (word (extra r) d a)++s))
      .done (loaded r d a s) (price w d N.size) := by
  have parity : (a.2.natAbs%2=1) ↔ a.2%2≠0 := by omega
  rw [row_form,word,data,bits,List.map_append,List.append_assoc]
  unfold loaded
  rw [←decide_eq_decide.mpr parity]
  exact (labels w (code a.1) N.size (r a.1).val (negative a.1) _).trans (split h s _ _)

end Read
end BitTape.Rational
#print axioms BitTape.Rational.Read.run
