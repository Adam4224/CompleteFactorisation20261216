module

public import BitYArithmeticPow

@[expose] public section

/-! The repeated-squaring loop reduces at each multiplication. Its
modulus must be positive for this bounded-width estimate. -/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

def mulRed (w : ℕ) := w*(64*w+60) + (w+w)*(159*w+192) + 53

theorem mul_mod {x y z ρ : T} {b e m p q r w : ℕ}
    (a : Counted x ρ (num b) p) (h : Counted y ρ (num e) q) (d : Counted z ρ (num m) r)
    (hb : b.size ≤ w) (he : e.size ≤ w) (hm : m.size ≤ w) :
    Within (.app (.app modCode (.app (.app mulCode x) y)) z) ρ (num (b*e%m))
      (p+q+r+mulRed w) := by
  obtain ⟨i,hi,ei⟩ := mul_counted a h
  obtain ⟨j,hj,ej⟩ := mod_counted ei d
  have size := (size_mul b e).trans (Nat.add_le_add hb he)
  have h1 := mul_le hb he
  have h2 := divCost_le size hm
  unfold mulRed
  exact ⟨j,by omega,ej⟩

def powModStep (w : ℕ) := 2*mulRed w+42

theorem powMod_loop (ρ : T) (b e m w : ℕ) (pos : 0 < m) (hb : b.size ≤ w) (hm : m.size ≤ w) :
    Within powModLoop (PowFrame ρ b e m) (num (Nat.powMod b e m))
      (e.size * powModStep w + 392) := by
  induction e using Nat.strong_induction_on generalizing b with
  | ind e ih =>
    have base : Counted (.fst .arg) (PowFrame ρ b e m) (num b) 3 := .fst (.fst .env)
    have exponent : Counted (.fst (.snd .arg)) (PowFrame ρ b e m) (num e) 4 :=
      .fst (.snd (.fst .env))
    have modulus : Counted (.snd (.snd .arg)) (PowFrame ρ b e m) (num m) 4 :=
      .snd (.snd (.fst .env))
    by_cases hz : e=0
    · subst e
      rw [Nat.powMod_zero]
      obtain ⟨i,hi,ei⟩ := mod_counted (m := 1) .literal modulus
      simp only [divCost,Nat.size_one,one_mul] at hi
      exact ⟨_,by omega,.no (zero exponent) ei⟩
    have ep := Nat.pos_of_ne_zero hz
    obtain ⟨i,hi,square⟩ := mul_mod base base modulus hb hb hm
    have hsq := (Nat.size_le_size (Nat.mod_lt (b*b) pos).le).trans hm
    obtain ⟨c,hc,ec⟩ := ih (e/2) (by omega) (b*b%m) hsq
    have recCall : Counted (.app .self (.mk
        (.app (.app modCode (.app (.app mulCode (.fst .arg)) (.fst .arg))) (.snd (.snd .arg)))
        (.mk (.snd (.fst (.snd .arg))) (.snd (.snd .arg)))))
        (PowFrame ρ b e m) (num (Nat.powMod (b*b%m) (e/2) m)) (2+(i+(5+4+1)+1)+c+1) :=
      .app (.snd .env) (.mk square (.mk (half exponent) modulus)) ec
    rw [Nat.powMod,ite_eq_right hz,half_size ep,add_mul,one_mul]
    unfold powModStep at *
    by_cases ho : e%2=1
    · rw [ite_eq_left ho]
      have hr : (Nat.powMod (b*b%m) (e/2) m).size ≤ w := by
        rw [Nat.powMod_def]
        exact (Nat.size_le_size (Nat.mod_lt _ pos).le).trans hm
      obtain ⟨j,hj,mult⟩ := mul_mod recCall base modulus hr hb hm
      exact ⟨_,by omega,positive exponent ep (.yes (odd exponent ho) mult)⟩
    · rw [ite_eq_right ho]
      exact ⟨_,by omega,positive exponent ep (.no (even exponent ho) recCall)⟩

def powModCost (b e m : ℕ) := e.size * powModStep (max b.size m.size) + 414

theorem powMod_counted {x y z ρ : T} {b e m p q r : ℕ}
    (a : Counted x ρ (num b) p) (h : Counted y ρ (num e) q) (d : Counted z ρ (num m) r)
    (pos : 0 < m) :
    Within (.app (.app (.app powModCode x) y) z) ρ (num (Nat.powMod b e m))
      (p+q+r+powModCost b e m) := by
  obtain ⟨c,hc,ec⟩ := powMod_loop _ b e m (max b.size m.size) pos
    (le_max_left _ _) (le_max_right _ _)
  refine ⟨_,?_,.app (.app (.app .lam a .lam) h .lam) d
    (.app .lam (.mk (.fst (.snd (.snd (.snd (.snd .env)))))
      (.mk (.fst (.snd (.snd .env))) (.fst .env))) ec)⟩
  unfold powModCost
  omega

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.powMod_counted
