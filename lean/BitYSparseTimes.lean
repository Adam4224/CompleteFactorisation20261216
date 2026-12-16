module

public import BitYSparsePoly

@[expose] public section

/-! Cost polynomial multiplication by the scaled rows and additions
executed at each coefficient, preserving any unvisited tails. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparseCorePrice.Recovery (Tape)
open BitSparsePaidScan (degree trim)
variable {a b : Tape w} {W : ℕ}
variable {z' : Packed w}
open BitSparsePaidPoly (scale)

def polyTimes (f : Word) (hf : f.length≤w+1) (a b : Tape w) :=
  BitSparsePaidPoly.times f hf a b

def timesOut : T :=
  receipt (.fst .arg)
    (plus (plus (plus (fee (index 1)) (fee (index 2))) (fee .arg)) (lit 4))
def timesAdd : T :=
  .app (.lam timesOut) (walk polyAddBody (.fst (.fst (index 2)))
    (.mk (.fst .arg) (.mk (zeroPacked (.fst (.fst (index 2)))) (.fst (index 1)))))
def timesScale : T := .app (.lam timesAdd)
  (walk polyScale (.fst (index 1)) (.mk (.fst (.fst (.snd (index 1)))) (.snd (.snd (index 1)))))
def timesBody : T := .branch (.fst (.snd .arg)) (receipt (lit 0) (lit 1))
  (.app (.lam timesScale) (.app .self
    (.mk (.fst .arg) (.mk (.snd (.fst (.snd .arg))) (.snd (.snd .arg))))))

theorem poly_times (hf : f.length≤w+1) (h : RW f x) (ha : TapeRep w a y) (hb : TapeRep w b z)
    (ok : (polyTimes f hf a b).work≤B) (ρ : T) :
    ∃ u,Within timesBody (push (.pair (.pair (num w) x) (.pair y z)) timesBody ρ)
      (paid u (polyTimes f hf a b).work) ((polyTimes f hf a b).work*unitTime w B) ∧
      TapeRep w (polyTimes f hf a b).value u := by
  induction a generalizing y with
  | nil =>
    change y=.nil at ha
    subst y
    refine ⟨.nil,(Within.arg.right.left.no (paid_eval .literal .literal)).mono ?_,rfl⟩
    change _ ≤ 1*unitTime w B
    unfold unitTime
    omega
  | cons d a ih =>
    obtain ⟨v,y,rfl,hv,hy⟩ := ha
    let P := scale f hf d b
    let R := polyTimes f hf a b
    let Q := polyPlus P.value (BitSparseCorePrice.pack 0::R.value)
    change P.work+R.work+Q.work+4≤B at ok
    obtain ⟨r,er,hr⟩ := ih hy (show R.work≤B by omega)
    let args := T.pair (.pair (num w) x) (.pair (.pair v y) z)
    let env := push args timesBody ρ
    let sub := push (paid r R.work) timesScale env
    have cap := idx 1 args (env:=sub) rfl
    have recd := (Within.self (x:=args)).app (Within.arg.left.mk
      (Within.arg.right.left.right.mk Within.arg.right.right)) er
    obtain ⟨u,eu,hu⟩ := poly_scale hf h hv hb (show P.work≤B by omega) sub
    have scaled := Within.lam.app (cap.left.mk (cap.right.left.left.mk cap.right.right)) eu
    let plusEnv := push (paid u P.work) timesAdd sub
    have width := (idx 2 args (env:=plusEnv) rfl).left.left
    have prev := idx 1 (paid r R.work) (env:=plusEnv) rfl
    obtain ⟨zero,ez,hz⟩ := zero_packed width
    have rhs : TapeRep w (BitSparseCorePrice.pack 0::R.value) (.pair zero r) := ⟨_,_,rfl,hz,hr⟩
    obtain ⟨l,el,hl⟩ := poly_add hu rhs (show Q.work≤B by omega) plusEnv
    have add := Within.lam.app (width.mk (Within.arg.left.mk (ez.mk prev.left))) el
    let out := push (paid l Q.work) timesOut plusEnv
    have init := plusB (idx 1 (paid u P.work) (env:=out) rfl).right.left
      (idx 2 (paid r R.work) (env:=out) rfl).right.left (show P.work+R.work≤B by omega)
    have bill := plusB (plusB init Within.arg.right.left
      (show P.work+R.work+Q.work≤B by omega)) .literal ok
    refine ⟨_,(Within.arg.right.left.yes (Within.lam.app recd (Within.lam.app scaled
      (Within.lam.app add (paid_eval Within.arg.left bill))))).mono ?_,hl⟩
    change _ ≤ (P.work+R.work+Q.work+4)*unitTime w B
    simp only [Nat.add_mul _ _ (unitTime w B)]
    unfold Q R P unitTime
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.poly_times
