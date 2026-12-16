module

public import BitYSparseDiag

@[expose] public section

/-! Explicit staging of the two supports and diagonal vectors. A single
fixed tree contains all parameters shared between successive advances. -/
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

variable {fw : Table m (List (Fin c))} {bw : Table c (List (Fin m))}
    {d v : Vector m w} {e : Vector c w}

def mount (m c w f fw bw d e : T) : T :=
  .mk (.mk (.mk m c) (.mk w f)) (.mk (.mk fw bw) (.mk d e))

structure Ready (f : Word) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (d : Vector m w) (e : Vector c w) (x : T) : Prop where
  hm : x.left.left.left=num m
  hc : x.left.left.right=num c
  hw : x.left.right.left=num w
  hf : RW f x.left.right.right
  hfw : RSupport m c fw x.right.left.left
  hbw : RSupport c m bw x.right.left.right
  hd : RVector m w d x.right.right.left
  he : RVector c w e x.right.right.right

variable {p : T} {i : ℕ}

theorem Ready.em (h : Ready f fw bw d e x) (g : Within p ρ x i) :
    Within (.fst (.fst (.fst p))) ρ (num m) (i+3) :=
  h.hm ▸ g.fst.fst.fst

theorem Ready.ec (h : Ready f fw bw d e x) (g : Within p ρ x i) :
    Within (.snd (.fst (.fst p))) ρ (num c) (i+3) :=
  h.hc ▸ g.fst.fst.snd

theorem Ready.ew (h : Ready f fw bw d e x) (g : Within p ρ x i) :
    Within (.fst (.snd (.fst p))) ρ (num w) (i+3) :=
  h.hw ▸ g.fst.snd.fst

def matrixCall (m n w s v : T) : T :=
  .app (.app (.app (.app (.app YPrograms.code.BitSparsePaidVector.matrix m) n) w) s) v

theorem matrix_eval {s : Table m (List (Fin n))} {a : Vector n w}
    {q r u v : T} {j k l h : ℕ}
    (hs : RSupport m n s x) (ha : RVector n w a y)
    (em : Within p ρ (num m) i) (en : Within q ρ (num n) j) (ew : Within r ρ (num w) k)
    (es : Within u ρ x l) (ea : Within v ρ y h) :
    ∃ z,Within (matrixCall p q r u v) ρ z
      (i+j+k+l+h+matrixCost m n w (edges s.get).length+10) ∧
      RVector m w (BitSparseCorePrice.applyMatrix s a).1 z.left ∧
      z.right.left=num (matrix s a).work := by
  obtain ⟨z,ez,hz⟩ := matrix_counted hs ha ρ
  have eval := ((((Within.lam.app em .lam).app en .lam).app ew .lam).app es .lam).app ea ez
  refine ⟨z,eval.mono (by omega),?_,hz.2.1⟩
  rw [←(matrix s a).agrees]
  exact hz.1

def advBound (m c w S : ℕ) :=
  S*(8*(w+1)+3)+(m+c)*(w+1+4+50*(w+1)^2+2+4)
def advCost (m c w S L : ℕ) :=
  matrixCost c m w L+diagCost c w+matrixCost m c w S+diagCost m w+
    3*tick (advBound m c w (S+L))+240

theorem advance_work (hf : f.length≤w+1) (fw : Table m (List (Fin c)))
    (bw : Table c (List (Fin m))) (d : Vector m w) (e : Vector c w) (v : Vector m w) :
    (advance f hf fw bw d e v).work=
      let a := (BitSparseCorePrice.applyMatrix bw v).1
      let b := BitSparseCorePrice.diagonal f e a
      let z := (BitSparseCorePrice.applyMatrix fw b).1
      (matrix bw v).work+((diag f hf e a).work+((matrix fw b).work+(diag f hf d z).work)) := by
  change (matrix bw v).work+((diag f hf e (matrix bw v).value).work+
    ((matrix fw (diag f hf e (matrix bw v).value).value).work+
    (diag f hf d (matrix fw (diag f hf e (matrix bw v).value).value).value).work))=_
  rw [(matrix bw v).agrees,(diag f hf e _).agrees,(matrix fw _).agrees]

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.advance_work
