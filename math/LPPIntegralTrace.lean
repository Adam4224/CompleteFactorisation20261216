module

public import LPPQuadraticOrder
public import LPPWeilSupply

@[expose] public section

/-! Astra 6.2. The actual double quadratic order of LPP II §7.
The trace multiplier is proved directly in its integral rank-four model. -/
noncomputable section
namespace LPPIntegralTrace
open LPPQuadraticOrder
open scoped Polynomial Matrix
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

abbrev RealOrder (a b : ℤ) := Order a b

instance realOrderNontrivial (a b : ℤ) : Nontrivial (RealOrder a b) :=
  genNontrivial a b

abbrev FullOrder (p a b : ℤ) :=
  Order (gen a b) (algebraMap ℤ (RealOrder a b) p)

instance fullOrderNontrivial (p a b : ℤ) : Nontrivial (FullOrder p a b) :=
  genNontrivial (gen a b) (algebraMap ℤ (RealOrder a b) p)

abbrev zMap (a b : ℤ) : ℤ →+* RealOrder a b := algebraMap ℤ (RealOrder a b)

abbrev rMap (p a b : ℤ) : RealOrder a b →+* FullOrder p a b :=
  algebraMap (RealOrder a b) (FullOrder p a b)

def traceRoot (a b : ℤ) : RealOrder a b := gen a b

def traceConjugate (a b : ℤ) : RealOrder a b := zMap a b a - traceRoot a b

def unitRoot (p a b : ℤ) : FullOrder p a b := gen (gen a b) (zMap a b p)

def deltaReal (a b : ℤ) : ℤ := a^2-4*b

def deltaFull (p a b : ℤ) : ℤ := (b+4*p)^2-4*p*a^2

def normGap (p a b : ℤ) : RealOrder a b := (traceRoot a b)^2-4*zMap a b p

def normGapConj (p a b : ℤ) : RealOrder a b := (traceConjugate a b)^2-4*zMap a b p

def codifferentInverse (p a b : ℤ) : FullOrder p a b :=
  rMap p a b (gap a b) * gap (gen a b) (zMap a b p)

def dualNumerator (p a b : ℤ) : FullOrder p a b :=
  rMap p a b (normGapConj p a b) * codifferentInverse p a b

def top (p a b : ℤ) (x : FullOrder p a b) : ℤ :=
  coordinate a b (coordinate (gen a b) (zMap a b p) x 1) 1

theorem realDiscriminant (a b : ℤ) : Algebra.discr ℤ (basis a b)=deltaReal a b :=
  traceDiscriminant a b

theorem relativeDiscriminant (p a b : ℤ) :
    Algebra.discr (RealOrder a b) (basis (gen a b) (zMap a b p)) = normGap p a b := by
  exact traceDiscriminant (gen a b) (zMap a b p)

theorem normConjugate (p a b : ℤ) :
    normGap p a b * normGapConj p a b = zMap a b (deltaFull p a b) := by
  let S := traceRoot a b
  let T := traceConjugate a b
  let A := zMap a b a
  let B := zMap a b b
  let P := zMap a b p
  have sum : S+T=A := by dsimp only [S,T,A,traceConjugate]; ring
  have mul : S*T=B := by
    have s2 : S^2=A*S-B := genSq a b
    dsimp only [T,traceConjugate,S,A,B] at *
    linear_combination -s2
  calc
    _ = (S^2-4*P)*(T^2-4*P) := rfl
    _ = ((S*T)+4*P)^2-4*P*(S+T)^2 := by ring
    _ = (B+4*P)^2-4*P*A^2 := by rw [mul,sum]
    _ = _ := by simp [deltaFull,P,A,B]

theorem relativeDiscriminantNorm (p a b : ℤ) :
    Algebra.norm ℤ (normGap p a b)=deltaFull p a b := by
  have calcGap : normGap p a b =
      zMap a b (-b-4*p)+zMap a b a*gen a b := by
    simp only [normGap,traceRoot,genSq,map_sub,map_neg,map_mul,map_ofNat]
    ring
  rw [calcGap,normAffine,deltaFull]
  ring

theorem traceTower (p a b : ℤ) (x : FullOrder p a b) :
    Algebra.trace ℤ (FullOrder p a b) x =
      Algebra.trace ℤ (RealOrder a b) (Algebra.trace (RealOrder a b) (FullOrder p a b) x) :=
  (Algebra.trace_trace_of_basis (basis a b) (basis (gen a b) (zMap a b p)) x).symm

theorem dualProduct (p a b : ℤ) :
    codifferentInverse p a b*dualNumerator p a b =
      algebraMap ℤ (FullOrder p a b) (deltaReal a b*deltaFull p a b) := by
  calc
    _ = (rMap p a b (gap a b))^2 * (gap (gen a b) (zMap a b p))^2 *
        rMap p a b (normGapConj p a b) := by
      simp only [codifferentInverse,dualNumerator]
      ring
    _ = rMap p a b (zMap a b (deltaReal a b)*normGap p a b*normGapConj p a b) := by
      rw [←map_pow,gapSquared,gapSquared]
      simp only [map_mul,deltaReal,normGap,traceRoot]
    _ = _ := by
      rw [mul_assoc,normConjugate,←map_mul]
      exact (IsScalarTower.algebraMap_apply ℤ (RealOrder a b) (FullOrder p a b) _).symm

theorem traceDualNumerator (p a b : ℤ) (x : FullOrder p a b) :
    Algebra.trace ℤ (FullOrder p a b) (dualNumerator p a b*x) =
      deltaReal a b*deltaFull p a b*top p a b x := by
  let A := RealOrder a b
  let B := FullOrder p a b
  let c := coordinate (gen a b) (zMap a b p) x 1
  let g := gap (gen a b) (zMap a b p)
  have rel : Algebra.trace A B (dualNumerator p a b*x) =
      zMap a b (deltaFull p a b)*(gap a b*c) := by
    have mult : dualNumerator p a b*x =
        rMap p a b (normGapConj p a b*gap a b)*(g*x) := by
      simp only [dualNumerator,codifferentInverse,map_mul,g]
      ring
    rw [mult,←Algebra.smul_def,map_smul,smul_eq_mul,traceGapAny]
    have rearrange : normGapConj p a b*gap a b*((gen a b^2-4*zMap a b p)*c) =
        (normGap p a b*normGapConj p a b)*(gap a b*c) := by
      unfold normGap traceRoot
      ring
    rw [rearrange,normConjugate]
  rw [traceTower,rel,←Algebra.smul_def,map_smul,smul_eq_mul,traceGapAny]
  unfold top
  dsimp only [c,deltaReal]
  ring

theorem positiveDenominator {p : ℕ} {a b : ℤ} (large : 8100≤p)
    (box : LPPWeilBox.InBox p a b) :
    0<deltaReal a b*deltaFull (p:ℤ) a b := by
  have p0 : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have positive := (mul_pos (show (0:ℝ)<16 by norm_num) (pow_pos p0 3)).trans_le
    (LPPWeilBox.discriminantProduct large box)
  exact_mod_cast positive

end LPPIntegralTrace
#print axioms LPPIntegralTrace.realDiscriminant
#print axioms LPPIntegralTrace.relativeDiscriminantNorm
#print axioms LPPIntegralTrace.dualProduct
#print axioms LPPIntegralTrace.traceDualNumerator
