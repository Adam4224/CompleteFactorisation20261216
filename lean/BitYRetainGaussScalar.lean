module

public import BitYRetainGaussEndpoint
public import BitYRetainGaussInputs
public import BitYArithmeticInverse
public import BitYPreDenseOps

@[expose] public section

/-! Count the chronological scalar from two evaluated vectors. The
determinant is computed once. Only the real coordinate of the first
vector needs another access after building it. -/
namespace BitYRetainGauss
open BitXCode BitYCost BitXHeap.Tree
open BitYArithmetic (intMulCost intDivCost)
open BitYPre (residueBasicCost residueInvCost mod_mul_counted mod_inv_counted residue_cast_counted)
open ConcretePrivateMultiplier (index)
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

variable {i j k l W N t : ℕ} {P Q X Y ρ : T} {d r s : ℤ} {z w : Zsqrtd d}

def vector (z : Zsqrtd d) := T.pair (integer z.re) (.pair (integer z.im) .nil)

def area (X Y : T) :=
  T.app (.app intSubCode (.app (.app intMulCode X.fst) Y.snd.fst))
    (.app (.app intMulCode X.snd.fst) Y.fst)

def areaCost (W : ℕ) := 2*intMulCost W W+544*W+180

theorem times_run (hr : r.natAbs.size≤W) (hs : s.natAbs.size≤W)
    (h : Within X ρ (integer r) i) (g : Within Y ρ (integer s) j) :
    Within (.app (.app intMulCode X) Y) ρ (integer (r*s)) (i+j+intMulCost W W) := by
  obtain ⟨_,u,a⟩ := h
  obtain ⟨_,v,b⟩ := g
  exact Within.mono (BitYArithmetic.intMul_counted a b) (by unfold intMulCost; gcongr)

theorem area_run (hz : Tiny W z) (hw : Tiny W w)
    (h : Within X ρ (vector z) i) (g : Within Y ρ (vector w) j) :
    Within (area X Y) ρ (integer (ConcretePrivateMultiplier.index z w)) (2*i+2*j+areaCost W) := by
  obtain ⟨_,p,a⟩ := times_run hz.1 hw.2 h.left g.right.left
  obtain ⟨_,q,b⟩ := times_run hz.2 hw.1 h.right.left g.left
  have cap := mul_limit hz.1 hw.2
  have cap' := mul_limit hz.2 hw.1
  exact Within.mono (BitYArithmetic.intSub_counted a b) (by unfold areaCost; omega)

theorem signed (hr : r.natAbs.size≤W)
    (hn : Within P ρ (num N) i) (h : Within X ρ (integer r) j) :
    Within (.app (.app zmodIntCastCode P) X) ρ (residue N r)
      (i+j+intDivCost W N.size+30) := by
  let b := zmodIntCastBody (.fst .outer) .arg
  let e := T.pair (integer r) (.pair b (.pair (num N) (.pair (.lam b) ρ)))
  have u : Counted (.fst .outer) e (num N) 4 := .fst (.snd (.snd .env))
  have v : Counted .arg e (integer r) 2 := .fst .env
  have a := BitYArithmetic.zmodIntCast_counted u v
  have c : intDivCost r.natAbs.size N.size ≤ intDivCost W N.size := by
    unfold intDivCost; gcongr
  exact (Within.app (.app .lam hn .lam) h a).mono (by omega)

def scalar (P Q X Y : T) :=
  T.app (.app (.app zmodMulCode P)
    (.app (.app (.app zmodMulCode P) (.app (.app zmodIntCastCode P) X.fst))
      (.app (.app zmodInvCode P) (.app (.app zmodIntCastCode P) (area X Y)))))
    (.app (.app zmodNatCastCode P) Q)

def fee (N W : ℕ) := areaCost W + 2*intDivCost W N.size + 2*residueBasicCost N.size +
  residueInvCost N.size + W*(159*N.size+192)+250

theorem scalar_run (pos : 0<N) (ht : t.size≤W)
    (hz : Tiny W z) (hw : Tiny W w) (det : (ConcretePrivateMultiplier.index z w).natAbs.size≤W)
    (hn : Within P ρ (num N) i) (hq : Within Q ρ (num t) j)
    (h : Within X ρ (vector z) k) (g : Within Y ρ (vector w) l) :
    Within (scalar P Q X Y) ρ (residue N (PrivateChronological.readScalar N t z w))
      (6*i+j+3*k+2*l+fee N W) := by
  have a := signed hz.1 hn h.left
  have b := mod_inv_counted pos hn (signed det hn (area_run hz hw h g))
  have c := mod_mul_counted pos hn (mod_mul_counted pos hn a b) (residue_cast_counted pos hn hq)
  have u := BitYArithmetic.divCost_le ht (le_refl N.size)
  exact c.mono (by unfold fee; omega)

open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct

theorem actual (I J : Reduced N) :
    let out := PairCode.reduce (KalaiClassLaw.disc N) (.ofAccepted I) (.ofAccepted J)
    let z := out.2.1
    let w := out.2.2
    Within P ρ (num N) i → Within Q ρ (num J.a) j →
    Within X ρ (vector z) k → Within Y ρ (vector w) l →
    Within (scalar P Q X Y) ρ (residue N (PrivateChronological.readScalar N J.a z w))
      (6*i+j+3*k+2*l+fee N (width N)) := by
  intro out z w
  obtain ⟨_,_,zr,zi,wr,wi,det⟩ := endpoint I J
  have neg := disc_negative I
  unfold KalaiClassLaw.disc at neg
  have t : J.a^2≤4*N := J.leading_square_bound
  have b := (Nat.size_le_size (show J.a≤4*N by nlinarith)).trans (BitYArithmetic.size_mul 4 N)
  rw [show Nat.size 4=3 from rfl] at b
  exact scalar_run (N:=N) (t:=J.a) (W:=width N) (z:=z) (w:=w) (by omega) (by unfold width; omega) ⟨zr,zi⟩ ⟨wr,wi⟩ det

end BitYRetainGauss
#print axioms BitYRetainGauss.actual
