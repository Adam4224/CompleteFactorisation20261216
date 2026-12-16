module

public import BitYProbeCountDivBounds
public import BitYPreDenseLead
public import BitYPreDenseProduct
public import BitYPreDenseGrowth

@[expose] public section

/-! Cancellation primitives shared by the plain and metered dense
long division routines. The monomial is constructed as a low-order
zero prefix followed by its leading coefficient. -/
namespace BitYPre
open BitXCode BitYCost BitCantorDenseCoefficients
open BitCantorDenseDegree (degree zero lc trim)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def monoLoop : T :=
  .branch .arg (.mk .outer (.literal .nil))
    (.mk (.literal .nil) (.app .self (.app predCode .arg)))

def monoTerm (k a : T) := T.app (.mk (.literal monoLoop) a) k

theorem mono_count (n : ℕ) (pos : 0<n) (a : ZMod n) (k : ℕ) :
    Within monoLoop (.pair (num k) (.pair monoLoop (residue n a))) (denseTree (monomial k a))
      (k*(15*k.size+22)+9) := by
  induction k with
  | zero =>
    rw [num_zero]
    exact (Within.no Within.arg (Within.outer.mk .literal)).mono (by simp)
  | succ k ih =>
    have rep : denseTree (monomial (k+1) a) = .pair .nil (denseTree (monomial k a)) := by
      simp only [monomial,List.replicate_succ,List.cons_append,denseTree,List.foldr_cons,
        residue_pos pos,ZMod.val_zero,num_zero]
    rw [rep,Nat.succ_mul k]
    have d : Within (.app predCode .arg)
        (.pair (num (k+1)) (.pair monoLoop (residue n a))) (num k)
        (2+15*(k+1).size+6) := BitYArithmetic.pred_counted (n:=k+1) (p:=2) (.fst .env)
    have sz := Nat.size_le_size (show k ≤ k+1 by omega)
    have := Nat.mul_le_mul_left k (show 15*k.size+22 ≤ 15*(k+1).size+22 by omega)
    exact (Within.arg.positive (Nat.succ_pos k)
      (Within.literal.mk (Within.app Within.self d ih))).mono (by omega)

variable {n w i j k : ℕ} {a b : Dense (ZMod n)} {N A B ρ : T}

def divInspect (n w : ℕ) := w*denseLeadRound n w + 120

theorem lead_bound (n : ℕ) {a w : ℕ} (le : a≤w) :
    a*denseLeadRound n a+120 ≤ divInspect n w := by
  unfold divInspect denseLeadRound
  gcongr

def denseInspection (fn N A : T) := T.app (.app fn N) A

def monomialCode (N A B : T) :=
  let d := T.app (.app subCode (denseInspection denseDegreeCode N A))
    (denseInspection denseDegreeCode N B)
  monoTerm d (denseInspection denseLcCode N A)

def monoPrice (n w : ℕ) :=
  3*divInspect n w + 121*w.size + w*(15*w.size+22)+120

theorem mono_term_count (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j)
    (hb : Within B ρ (denseTree b) k) (wa : a.length ≤ w) (wb : b.length ≤ w) :
    Within (monomialCode N A B) ρ (denseTree (cancelWord a b))
      (3*i+2*j+k+monoPrice n w) := by
  have lc' := dense_lc_counted pos hn ha
  have d := sub_apply (dense_degree_counted pos hn ha) (dense_degree_counted pos hn hb)
  have ca := lead_bound n wa
  have cb := lead_bound n wb
  have sa := Nat.size_le_size ((degree_length a).trans wa)
  have sb := Nat.size_le_size ((degree_length b).trans wb)
  have h : degree a - degree b ≤ w := (Nat.sub_le _ _).trans ((degree_length a).trans wa)
  have hd := Nat.size_le_size h
  have mul := Nat.mul_le_mul h (show 15*(degree a-degree b).size+22 ≤ 15*w.size+22 by omega)
  exact (Within.app (Within.literal.mk lc') d (mono_count n pos _ _)).mono
    (by unfold monoPrice; omega)

def nextCode (N A B Z : T) : T :=
  let p := T.app (.app (.app denseMulCode N) B) Z
  let s := T.app (.app (.app denseSubCode N) A) p
  .app (.app denseTrimCode N) s

def nextPrice (n w : ℕ) :=
  w*denseMulRound n w+(w+w+w)*denseUnitCost n+(w+w)*denseUnitCost n+320

theorem next_count {z : Dense (ZMod n)} {Z : T} {l : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j)
    (hb : Within B ρ (denseTree b) k) (hz : Within Z ρ (denseTree z) l)
    (wa : a.length ≤ w) (wb : b.length ≤ w) (wz : z.length ≤ w) :
    Within (nextCode N A B Z) ρ (denseTree (trim (sub a (mul b z))))
      (3*i+j+k+l+nextPrice n w) := by
  have h := dense_trim_counted pos hn (dense_sub_counted pos hn ha (dense_mul_counted pos hn hb hz))
  have prod : b.length*denseMulRound n z.length ≤ w*denseMulRound n w := by
    unfold denseMulRound
    gcongr
  have len : (mul b z).length ≤ w+w := (dense_mul_length b z).trans (Nat.add_le_add wb wz)
  have len' : (sub a (mul b z)).length ≤ w+w := by rw [sub_length]; omega
  have m1 := Nat.mul_le_mul_right (denseUnitCost n) (show a.length+(mul b z).length ≤ w+w+w by omega)
  have m2 := Nat.mul_le_mul_right (denseUnitCost n) len'
  exact h.mono (by unfold nextPrice; omega)

end BitYPre

set_option linter.hashCommand false in
#print axioms BitYPre.next_count
