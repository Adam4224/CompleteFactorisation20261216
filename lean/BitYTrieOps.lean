module

public import BitYTrieArray

@[expose] public section

/-! Counted array operations on evaluated arguments. Every lookup or
update pays for exactly one key scan. Extension also increments the
stored length with a binary carry pass on its low digits. -/
namespace BitYTrie
open BitXCode BitXHeap.Tree

theorem succ_counted (ρ : T) (n : ℕ) :
    ∃ c ≤ 15*n.size + 4, Counted succBody (.pair (num n) (.pair succBody ρ)) (num (n+1)) c := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases num_cases n with rfl | ⟨k,pos,rfl⟩ | ⟨k,rfl⟩
    · rw [show num (0+1)=.pair (.bit true) (num 0) from num_odd 0,num_zero]
      exact ⟨4,le_rfl,.no (i := 2) (j := 1) (.fst .env) .literal⟩
    · rw [num_even k pos,num_odd]
      have h := Nat.size_pos.mpr (by omega : 0<2*k)
      refine ⟨_,?_,.yes (.fst .env) (.no (.fst (.fst .env)) (.mk .literal (.snd (.fst .env))))⟩
      omega
    · obtain ⟨c,hc,ec⟩ := ih k (by omega)
      have sz : (2*k+1).size = k.size+1 := by
        simpa only [Nat.bit_true] using Nat.size_bit (b := true) (n := k)
          (by rw [Nat.bit_true]; exact Nat.succ_ne_zero _)
      rw [show 2*k+1+1=2*(k+1) by omega,num_even (k+1) (by omega),num_odd k,sz]
      refine ⟨_,?_,.yes (.fst .env) (.yes (.fst (.fst .env))
        (.mk .literal (.app (.snd .env) (.snd (.fst .env)) ec)))⟩
      omega

def getBody : T := .app (.lam readBody) (.mk (.snd (.fst .arg)) (.snd .arg))

def setBody : T :=
  let x := T.fst .arg
  let i := T.fst (.snd .arg)
  let v := T.snd (.snd .arg)
  .mk (.fst x) (.app (.lam writeBody)
    (.mk (.snd x) (.mk i (.mk v (.literal .nil)))))

def pushBody : T :=
  let x := T.fst .arg
  let v := T.snd .arg
  .mk (.app succCode (.fst x)) (.app (.lam writeBody)
    (.mk (.snd x) (.mk (.fst x) (.mk v (.literal .nil)))))

theorem get_counted (x : T) (i : ℕ) (z : T) :
    Counted getBody (.pair (.pair x (num i)) z) (read x.right i) (22*i.size+18) := by
  have h := read_app (arg := T.mk (.snd (.fst .arg)) (.snd .arg)) (i := i)
    (ρ := T.pair (.pair x (num i)) z) (t := x.right)
    (.mk (.snd (.fst (.fst .env))) (.snd (.fst .env)))
  rw [show 22*i.size+18 = 8+22*i.size+10 by omega]
  exact h

theorem set_counted (x : T) (i : ℕ) (v z : T) :
    Counted setBody (.pair (.pair x (.pair (num i) v)) z)
      (set x i v) (41*i.size+37) := by
  let ρ := T.pair (.pair x (.pair (num i) v)) z
  have a : Counted (.mk (.snd (.fst .arg)) (.mk (.fst (.snd .arg))
      (.mk (.snd (.snd .arg)) (.literal .nil))))
      ρ (.pair x.right (.pair (num i) (.pair v .nil))) 16 :=
    .mk (.snd (.fst (.fst .env))) (.mk (.fst (.snd (.fst .env)))
      (.mk (.snd (.snd (.fst .env))) .literal))
  rw [show 41*i.size+37 = 4+(16+41*i.size+16)+1 by omega]
  exact .mk (.fst (.fst (.fst .env))) (write_app a)

theorem push_counted (x : T) (n : ℕ) (v z : T) (len : x.left = num n) :
    ∃ c ≤ 56*n.size+42, Counted pushBody (.pair (.pair x v) z) (push x n v) c := by
  let ρ := T.pair (.pair x v) z
  have e : Counted (.fst (.fst .arg)) ρ (num n) 4 := by
    rw [←len]
    exact .fst (.fst (.fst .env))
  have a : Counted (.mk (.snd (.fst .arg)) (.mk (.fst (.fst .arg))
      (.mk (.snd .arg) (.literal .nil))))
      ρ (.pair x.right (.pair (num n) (.pair v .nil))) 15 :=
    .mk (.snd (.fst (.fst .env))) (.mk e (.mk (.snd (.fst .env)) .literal))
  obtain ⟨c,hc,ec⟩ := succ_counted ρ n
  refine ⟨_,?_,.mk (.app .lam e ec) (write_app a)⟩
  omega

end BitYTrie
