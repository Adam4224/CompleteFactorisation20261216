module

public import BitYClassIndex
public import BitYPreResidue
public import BitYArithmeticPrime

@[expose] public section

/-! Consume the retention coin at the terminal index, before rebuilding
the list of prime factors. The accumulator already contains the product. -/
noncomputable section
namespace BitYRetain
open BitXCode BitYCost BitYPre
open BitXCode (index)
open KalaiBinaryClassCursor (FactorList factored)
open KalaiFactoredBits (executeTape readIndex readIndex_lt retainTape readIndex_asCoin asCoin)
open BitYClassIndex (draw)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
set_option autoImplicit false
variable {M m lo b t a j k u i l : ℕ} {ρ x y z : T} {w : List Bool}

abbrev Answer := Option (List ℕ) × List Bool

def nums : List ℕ → T
  | [] => .nil
  | p::ps => .pair (num p) (nums ps)

def result : Answer → T
  | (none,w) => .pair .nil (.bits w)
  | (some ps,w) => .pair (.pair (.pair (nums ps) (.pair .nil .nil)) .nil) (.bits w)

def stop (lo a : ℕ) : Option ℕ × List Bool → Answer
  | (none,w) => (none,w)
  | (some k,w) => (if k<a then if lo≤a then some [] else none else none,w)

def cons (p : ℕ) (r : Answer) : Answer := (r.1.map (List.cons p),r.2)

def endAt (lo M b a : ℕ) : Answer → Answer
  | (none,w) => (none,w)
  | (some ps,w) =>
    let z := stop lo (a*ps.prod) (draw M b w)
    (z.1.map (fun _=>ps),z.2)

theorem finish (lo M b a : ℕ) (w : List Bool) :
    endAt lo M b a (some [],w) = stop lo a (draw M b w) := by
  simp only [endAt,mul_one,List.prod_nil]
  rcases draw M b w with ⟨_|k,z⟩
  · rfl
  · simp only [stop]; split <;> first | rfl | split <;> rfl

theorem prepend (lo M b a p : ℕ) (r : Answer) :
    endAt lo M b a (cons p r) = cons p (endAt lo M b (a*p) r) := by
  rcases r with ⟨_|ps,z⟩
  · rfl
  · simp [endAt,cons,Nat.mul_assoc,Function.comp_def]

def drawCode (m b w : T) := T.app (.app (.app BitYClassIndex.code m) b) w

theorem read (hx : Within x ρ (num m) i) (hy : Within y ρ (num b) j)
    (hz : Within z ρ (.bits w) k) :
    Within (drawCode x y z) ρ (BitYClassIndex.out (draw m b w))
      (i+j+k+BitYClassIndex.price m b+6) := by
  have h : Within (.app (.app BitYClassIndex.code x) y) ρ
      (BitYClassIndex.saved ρ m b) (i+j+5) :=
    (Within.app (.app .lam hx .lam) hy .lam).mono (by omega)
  exact ((BitYClassIndex.counted m b w ρ).run h hz).mono (by omega)

def coin : T :=
  let reject := T.mk (.literal .nil) (.snd .arg)
  let accept := T.mk (.literal (.pair (.pair .nil (.pair .nil .nil)) .nil)) (.snd .arg)
  .branch (.fst .arg) reject
    (.branch (.app (.app ltCode (.fst (.fst .arg))) (.snd .outer)) reject
      (.branch (.app (.app leCode (.fst .outer)) (.snd .outer)) reject accept))

theorem coin_run (lo a : ℕ) (r : Option ℕ × List Bool) :
    Within coin (.pair (BitYClassIndex.out r) (.pair coin (.pair (num lo) (num a))))
      (result (stop lo a r)) (76*a.size+150) := by
  rcases r with ⟨_|k,t⟩
  · exact (Within.no Within.arg.left (Within.literal.mk Within.arg.right)).mono (by omega)
  · let e := T.pair (BitYClassIndex.out (some k,t)) (.pair coin (.pair (num lo) (num a)))
    have arg : Within .arg e (.pair (.pair (num k) .nil) (.bits t)) 2 := .arg
    have x : Within (.fst .outer) e (num lo) 4 := Within.outer.left
    have y : Within (.snd .outer) e (num a) 4 := Within.outer.right
    have q := lt_apply arg.left.left y
    have p := le_apply x y
    have h := min_le_right k.size a.size
    have g := min_le_right lo.size a.size
    rw [stop]
    by_cases small : k<a
    · rw [ite_eq_left small]
      rw [decide_eq_true small] at q
      by_cases fit : lo≤a
      · rw [ite_eq_left fit]
        rw [decide_eq_true fit] at p
        exact (arg.left.yes (q.yes (p.yes (Within.literal.mk arg.right)))).mono (by omega)
      · rw [ite_eq_right fit]
        rw [decide_eq_false fit] at p
        exact (arg.left.yes (q.yes (p.no (Within.literal.mk arg.right)))).mono (by omega)
    · rw [ite_eq_right small]
      rw [decide_eq_false small] at q
      exact (arg.left.yes (q.no (Within.literal.mk arg.right))).mono (by omega)

def push : T :=
  .branch (.fst .arg) .arg
    (.mk (.mk (.mk (.mk .outer (.fst (.fst (.fst .arg)))) (.literal (.pair .nil .nil)))
      (.literal .nil)) (.snd .arg))

theorem push_run (p : ℕ) (r : Answer) :
    Within push (.pair (result r) (.pair push (num p))) (result (cons p r)) 35 := by
  rcases r with ⟨_|ps,t⟩
  · exact (Within.no Within.arg.left Within.arg).mono (by decide)
  · exact (Within.yes Within.arg.left
      ((((Within.outer.mk Within.arg.left.left.left).mk Within.literal).mk Within.literal).mk
        Within.arg.right)).mono (by decide)

end BitYRetain
