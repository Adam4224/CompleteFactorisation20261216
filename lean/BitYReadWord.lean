module

public import BitYCoin
public import BitYTrieScan

@[expose] public section

/-! Read the required prefix, returning the untouched suffix by reference.
The counted bound also covers a short input. -/
namespace BitYCoin
open BitXCode BitYCost KalaiExactCoin

def output (k : ℕ) : Option (Word k × List Bool) → T
  | none => .nil
  | some (w,t) => .pair (.pair (digits k w) (.bits t)) .nil

theorem output_repr (k : ℕ) (o : Option (Word k × List Bool)) :
    RO (RP (RWord k) (RL RB)) o (output k o) := by
  rcases o with _ | ⟨w,t⟩
  · rfl
  exact ⟨_,rfl,_,_,rfl,(repr k w _).mpr rfl,bool_bits t⟩

theorem input_repr (w : List Bool) (x : T) (h : RL RB w x) : x = T.bits w := by
  induction w generalizing x with
  | nil => exact h
  | cons b w ih =>
    obtain ⟨_,_,rfl,rfl,tail⟩ := h
    rw [ih _ tail]
    rfl

def pack : T :=
  let b := T.fst (.snd (.fst .outer))
  .branch .arg (.literal .nil) (.mk (.mk (.mk b (.fst (.fst .arg))) (.snd (.fst .arg))) (.literal .nil))

def loop : T :=
  let i := T.fst .arg
  let t := T.snd .arg
  .branch i (.mk (.mk (.literal .nil) t) (.literal .nil))
    (.branch t (.literal .nil)
      (.app (.lam pack) (.app .self (.mk (.app predCode i) (.snd t)))))

def readCode : T := .lam (.lam (.app (.lam loop) (.mk (.fst .outer) .arg)))

theorem packed (k : ℕ) (b : Bool) (o : Option (Word k × List Bool)) (a t c : T) :
    Within pack (.pair (output k o) (.pair pack (.pair (.pair a (.pair (.bit b) t)) c)))
      (output (k+1) (o.map fun (w,z) => ((b,w),z))) 21 := by
  rcases o with _ | ⟨w,z⟩
  · exact (Within.no .arg .literal).mono (by decide)
  exact .yes .arg (.mk (.mk (.mk Within.outer.left.right.left Within.arg.left.left)
    Within.arg.left.right) .literal)

def price (k : ℕ) : ℕ := k*(15*k.size+50)+11

theorem read_loop (k : ℕ) (bits : List Bool) (ρ : T) :
    Within loop (.pair (.pair (num k) (.bits bits)) (.pair loop ρ))
      (output k (readWord k bits)) (price k) := by
  induction k generalizing bits with
  | zero =>
    rw [num_zero,readWord]
    exact (Within.no Within.arg.left (.mk (.mk .literal Within.arg.right) .literal)).mono (by decide)
  | succ k ih =>
    have cap : price k + (15*(k+1).size+50) ≤ price (k+1) := by
      unfold price
      rw [Nat.add_mul k 1,one_mul]
      have h := Nat.mul_le_mul_left k (show 15*k.size+50 ≤ 15*(k+1).size+50 by
        have : k.size ≤ (k+1).size := Nat.size_le_size (Nat.le_succ k)
        omega)
      omega
    apply Within.mono _ cap
    cases bits with
    | nil =>
      rw [readWord]
      exact (Within.positive Within.arg.left (Nat.succ_pos k)
        (.no Within.arg.right .literal)).mono (by omega)
    | cons b bs =>
      rw [readWord]
      let env := T.pair (.pair (num (k+1)) (.bits (b::bs))) (.pair loop ρ)
      have pred : Within predBody (.pair (num (k+1)) (.pair predBody env)) (num k)
          (15*(k+1).size+4) := BitYTrie.pred_counted _ (k+1)
      exact (Within.positive Within.arg.left (Nat.succ_pos k)
        (.yes Within.arg.right (.app .lam
          (.app Within.self (.mk (.app .lam Within.arg.left pred) Within.arg.right.right)
            (ih bs)) (packed k b _ _ _ _)))).mono (by omega)

theorem read_count (k : ℕ) (bits : List Bool) (c : T) :
    Within (.app (.lam loop) (.mk (.fst .outer) .arg))
      (.pair (.bits bits) (.pair (.app (.lam loop) (.mk (.fst .outer) .arg))
        (.pair (num k) c))) (output k (readWord k bits)) (price k+9) :=
  (Within.app .lam (.mk Within.outer.left .arg) (read_loop k bits _)).mono (by omega)

theorem read_rule (ρ : T) :
    Realizes (Arrow RN (fun k => Arrow (RL RB) (fun _ => RO (RP (RWord k) (RL RB)))))
      readWord readCode ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  intro bits v h
  rw [input_repr bits v h]
  exact ⟨_,(read_count k bits _).value,output_repr _ _⟩

end BitYCoin
#print axioms BitYCoin.read_rule
#print axioms BitYCoin.read_count
