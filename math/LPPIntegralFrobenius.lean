module

public import LPPIntegralTrace
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Astra 6.2. The two Frobenius elements in the actual integral
order of LPP II §7. The ordinary conditions give explicit Bezout
generators, and each positive power remains separated. -/
noncomputable section
namespace LPPIntegralFrobenius
open LPPQuadraticOrder LPPIntegralTrace Polynomial
open scoped Polynomial
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

def conjugateRoot (p a b : ℤ) : FullOrder p a b :=
  rMap p a b (gen a b)-unitRoot p a b

theorem rootSum (p a b : ℤ) :
    unitRoot p a b+conjugateRoot p a b=rMap p a b (gen a b) := by
  rw [conjugateRoot]
  ring

theorem rootProduct (p a b : ℤ) :
    unitRoot p a b*conjugateRoot p a b=algebraMap ℤ (FullOrder p a b) p := by
  have h := genSq (gen a b) (zMap a b p)
  change unitRoot p a b^2=rMap p a b (gen a b)*unitRoot p a b-
    rMap p a b (zMap a b p) at h
  rw [conjugateRoot,IsScalarTower.algebraMap_apply ℤ (RealOrder a b) (FullOrder p a b)]
  linear_combination -h

theorem traceRelation (p a b : ℤ) :
    (unitRoot p a b+conjugateRoot p a b)*
      (algebraMap ℤ (FullOrder p a b) a-(unitRoot p a b+conjugateRoot p a b))=
      algebraMap ℤ (FullOrder p a b) b := by
  rw [rootSum,IsScalarTower.algebraMap_apply ℤ (RealOrder a b) (FullOrder p a b) a,
    IsScalarTower.algebraMap_apply ℤ (RealOrder a b) (FullOrder p a b) b,←map_sub,←map_mul]
  apply congrArg (rMap p a b)
  linear_combination -(genSq a b)

theorem ordinaryCoprime {p : ℕ} {a b : ℤ} (prime : p.Prime) (ord : ¬(p:ℤ)∣b) :
    IsCoprime (unitRoot (p:ℤ) a b) (conjugateRoot (p:ℤ) a b) := by
  have base : IsCoprime (p:ℤ) b := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    change p.gcd b.natAbs=1
    exact prime.coprime_iff_not_dvd.mpr (fun h=>ord
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)))
  let s := unitRoot (p:ℤ) a b
  let t := conjugateRoot (p:ℤ) a b
  let m := algebraMap ℤ (FullOrder (p:ℤ) a b)
  let j := m a-(s+t)
  obtain ⟨u,v,e⟩ := base
  refine ⟨m u*t+m v*j,m v*j,?_⟩
  change (m u*t+m v*j)*s+(m v*j)*t=1
  have e' := congrArg m e
  simp only [map_add,map_mul,map_one] at e'
  calc
    _ = m u*(s*t)+m v*((s+t)*j) := by ring
    _ = m u*(m (p:ℤ))+m v*(m b) := by rw [rootProduct,traceRelation]
    _ = _ := e'

theorem detectsNonunit {p : ℕ} [Fact p.Prime] [NeZero p] (a b : ℤ) :
    ∃ map : FullOrder (p:ℤ) a b→+*AlgebraicClosure (ZMod p),map (unitRoot (p:ℤ) a b)=0 := by
  let E := AlgebraicClosure (ZMod p)
  let F : ℤ→+*E := (algebraMap (ZMod p) E).comp (Int.castRingHom (ZMod p))
  have p0 : F (p:ℤ)=0 := by
    change (algebraMap (ZMod p) E) ((p:ℤ):ZMod p)=0
    rw [Int.cast_natCast,ZMod.natCast_self,map_zero]
  have eqMap : (equation a b).map F=equation (F a) (F b) := by
    simp [equation,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul]
  have degree : (equation (F a) (F b)).degree≠0 := by
    rw [degree_eq_natDegree (equationMonic (F a) (F b)).ne_zero,equationDegree]
    decide
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ degree
  have root : (equation a b).eval₂ F x=0 := by
    rw [←eval_map,eqMap]
    exact hx
  let F' : RealOrder a b→+* E := AdjoinRoot.lift F x root
  have lower : F' (zMap a b (p:ℤ))=0 := by
    change AdjoinRoot.lift F x root (AdjoinRoot.of (equation a b) p)=0
    rw [AdjoinRoot.lift_of,p0]
  have liftZero :
      (equation (gen a b) (zMap a b (p:ℤ))).eval₂ F' 0=0 := by
    simp [equation] <;> exact lower
  let map : FullOrder (p:ℤ) a b→+*E := AdjoinRoot.lift F' 0 liftZero
  exact ⟨map,AdjoinRoot.lift_root liftZero⟩

theorem powerSeparated {p : ℕ} {a b : ℤ} (prime : p.Prime) (ord : ¬(p:ℤ)∣b)
    {n : ℕ} (positive : 0<n) :
    (unitRoot (p:ℤ) a b)^n≠(conjugateRoot (p:ℤ) a b)^n := by
  intro eq
  have cop := (ordinaryCoprime (a:=a) prime ord).pow (m:=n) (n:=n)
  rw [←eq,isCoprime_self] at cop
  letI : Fact p.Prime := ⟨prime⟩
  letI : NeZero p := ⟨prime.ne_zero⟩
  obtain ⟨f,z⟩ := detectsNonunit (p:=p) a b
  have bad := cop.map f
  rw [map_pow,z,zero_pow positive.ne'] at bad
  exact not_isUnit_zero bad

end LPPIntegralFrobenius
#print axioms LPPIntegralFrobenius.ordinaryCoprime
#print axioms LPPIntegralFrobenius.powerSeparated
