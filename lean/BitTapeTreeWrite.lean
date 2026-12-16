module

public import BitTapeTreeRead
public import BitTapePairCost

@[expose] public section

namespace BitTape.TreeIO
open BitXCode (T num)
open BitYCost (Call Within)
open BitXCursor.Heap (inputCode)
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000

def write : T :=
  .branch (.fst .arg)
    (.mk (.literal (.bit true)) (.snd .arg))
    (.mk (.literal (.bit false))
      (.app .self (.mk (.fst (.fst .arg))
        (.app .self (.mk (.snd (.fst .arg)) (.snd .arg))))))

theorem writes (x : T) (t : List Bool) (e : T) : Within write
    (frame write (.pair x (.bits t)) e) (.bits (word x++t)) (40*width x) := by
  induction x generalizing t with
  | nil =>
    have a : Within (.fst .arg) (frame write (.pair .nil (.bits t)) e) .nil 3 := Within.arg.left
    exact (Within.no a (Within.mk Within.literal Within.arg.right)).mono (by rw [nil_width];decide)
  | pair x y ix iy =>
    let s := frame write (.pair (.pair x y) (.bits t)) e
    have a : Within (.fst .arg) s (.pair x y) 3 := Within.arg.left
    have h : Within (.app .self (.mk (.snd (.fst .arg)) (.snd .arg))) s (.bits (word y++t))
        (2+(4+3+1)+40*width y+1) := Within.app Within.self (Within.mk a.right Within.arg.right) (iy t)
    have b := Within.app (Within.self (x:=T.pair (.pair x y) (.bits t)) (f:=T.pair write e))
      (Within.mk a.left h) (ix (word y++t))
    rw [word,List.cons_append,List.append_assoc,pair_width]
    exact (Within.yes a (Within.mk Within.literal b)).mono (by omega)

def finish : T := .mk (.app (.literal (.pair write .nil)) (.mk (.fst .arg) (.literal .nil)))
  (.branch (.snd .arg) (.literal (num 0)) (.literal (num 1)))

theorem finish_run (y : T) (b : Bool) (e : T) : Within finish
    (frame finish (.pair y (.bit b)) e) (.pair (num (token y)) (num b.toNat)) (40*width y+16) := by
  have w := writes y [] .nil
  rw [List.append_nil] at w
  have u : Within (.branch (.snd .arg) (.literal (num 0)) (.literal (num 1)))
      (frame finish (.pair y (.bit b)) e) (num b.toNat) 5 := by
    cases b
    · exact Within.no (i:=3) Within.arg.right Within.literal
    · exact Within.yes (i:=3) Within.arg.right Within.literal
  rw [number]
  exact (Within.mk (Within.app Within.literal (Within.mk Within.arg.left Within.literal) w)
    u).mono (by omega)

def call (p : T) : T := .app (.lam finish) (.app (.literal p)
  (.fst (.app (.literal (.pair parse .nil)) (.fst .env))))

def visits (x y : T) (n : ℕ) := 40*width x+40*width y+n+40

theorem counted {p x y : T} {b : Bool} {n : ℕ} (h : Call p x (.pair y (.bit b)) n) :
    Within (call p) (inputCode (token x) 0 []) (.pair (num (token y)) (num b.toNat))
      (visits x y n) := by
  let e := inputCode (token x) 0 []
  have a : Within (.fst .env) e (num (token x)) 2 := Within.env.left
  rw [number] at a
  have v := reads x [] .nil
  rw [List.append_nil] at v
  have u := h.run Within.literal (Within.app Within.literal a v).left
  exact (Within.app Within.lam u (finish_run y b e)).mono (by unfold visits;omega)

end BitTape.TreeIO
#print axioms BitTape.TreeIO.counted
