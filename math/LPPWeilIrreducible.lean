module

public import LPPWeilSupply
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-! Astra 6.2. The surviving LPP quartics are genuinely irreducible
over the rationals. The proof uses the actual no-real-root margin
and the trace equation of every complex root. -/
noncomputable section
namespace LPPWeilIrreducible
open Polynomial LPPWeilBox LPPWeilSupply
open scoped Polynomial ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

theorem directEval (p : ℕ) (a b : ℤ) (z : ℂ) :
    (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) z =
      (z^2+(p:ℂ))^2-(a:ℂ)*z*(z^2+(p:ℂ))+(b:ℂ)*z^2 := by
  simp only [weilPolynomial,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_C,eval₂_X]
  rfl

theorem noRealRoot {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b) (x : ℝ) :
    (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) (x:ℂ)≠0 := by
  intro root
  rw [directEval] at root
  have realEq : (x^2+(p:ℝ))^2-(a:ℝ)*x*(x^2+(p:ℝ))+(b:ℝ)*x^2=0 := by
    exact_mod_cast root
  have pp : (8100:ℝ)≤p := by exact_mod_cast large
  have p0 : (0:ℝ)<p := by linarith only [pp]
  have x0 : x≠0 := by
    intro ex
    rw [ex] at realEq
    norm_num at realEq
    exact p0.ne' (by exact_mod_cast realEq)
  let t := x+(p:ℝ)/x
  have cross : ((p:ℝ)/x)*x=(p:ℝ) := div_mul_cancel₀ _ x0
  have tz : t*x=x^2+(p:ℝ) := by
    dsimp only [t]
    linear_combination cross
  have largeT : 4*(p:ℝ)≤t^2 := by
    dsimp only [t]
    have Sq := sq_nonneg (x-(p:ℝ)/x)
    nlinarith only [cross,Sq]
  have rt := Real.sq_sqrt p0.le
  have small : 2*Real.sqrt p≤|t| := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (abs_nonneg t)
    rw [sq_abs,mul_pow,rt]
    exact_mod_cast largeT
  obtain ⟨ab,bb,_bh⟩ := boxReal box
  have absorb : |(a:ℝ)|≤(7/27:ℝ)*|t| :=
    ab.trans (by linarith only [small])
  have linearCap := mul_le_mul_of_nonneg_right absorb (abs_nonneg t)
  have signCap : (a:ℝ)*t ≤ |(a:ℝ)| * |t| := (le_abs_self _).trans_eq (abs_mul _ _)
  have ql : 0<t^2-(a:ℝ)*t+(b:ℝ) := by
    have squares : |t| * |t| = t^2 := by rw [←pow_two,sq_abs]
    nlinarith only [linearCap,signCap,bb,largeT,pp,squares]
  have z : (t^2-(a:ℝ)*t+(b:ℝ))*x^2=0 := by
    calc
      _ = (t*x)^2-(a:ℝ)*x*(t*x)+(b:ℝ)*x^2 := by ring
      _ = _ := by rw [tz,realEq]
  exact (mul_pos ql (sq_pos_of_ne_zero x0)).ne' z

theorem nonreal {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b) {z : ℂ}
    (root : (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) z=0) : z.im≠0 := by
  intro im
  have eq : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [im])
  rw [eq] at root
  exact noRealRoot large box z.re root

private theorem traceRoot {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b) {z : ℂ}
    (root : (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) z=0) :
    (2*z.re)^2-(a:ℝ)*(2*z.re)+(b:ℝ)=0 := by
  have n := LPPWeilOrderChoice.complexRootNorm large box root
  have z0 : z≠0 := by
    intro e
    have hi := nonreal large box root
    rw [e] at hi
    exact hi rfl
  have pp : z*conj z=(p:ℂ) := by rw [Complex.mul_conj,n,Complex.ofReal_natCast]
  have tr : ((2*z.re:ℝ):ℂ)=z+conj z := by
    apply Complex.ext <;> simp [two_mul]
  have multiply : ((2*z.re:ℝ):ℂ)*z=z^2+(p:ℂ) := by
    rw [tr]
    linear_combination pp
  have outcome :
      (((2*z.re:ℝ):ℂ)^2-(a:ℂ)*((2*z.re:ℝ):ℂ)+(b:ℂ))*z^2=0 := by
    rw [directEval] at root
    calc
      _ = (((2*z.re:ℝ):ℂ)*z)^2-(a:ℂ)*z*(((2*z.re:ℝ):ℂ)*z)+(b:ℂ)*z^2 := by ring
      _ = _ := by rw [multiply,root]
  have eq := (mul_eq_zero.mp outcome).resolve_right (pow_ne_zero _ z0)
  exact_mod_cast eq

theorem rationalSquareInteger {d : ℚ} {e : ℤ} (h : d^2=(e:ℚ)) :
    ∃j : ℤ,j^2=e := by
  have nr := congrArg Rat.den h
  rw [Rat.den_pow,Rat.den_intCast] at nr
  have hd : d.den=1 := by
    by_contra! hn
    have h1 : 1≤d.den := Nat.succ_le_of_lt d.den_pos
    have h2 : 2≤d.den := by omega
    have hpow := Nat.pow_le_pow_left h2 2
    omega
  have cast : d=(d.num:ℚ) := by
    have e := Rat.num_div_den d
    rw [hd,Nat.cast_one,div_one] at e
    exact e.symm
  refine ⟨d.num,?_⟩
  rw [cast] at h
  exact_mod_cast h

theorem monicTwoShape {g : ℚ[X]} (monic : g.Monic) (nd : g.natDegree=2) :
    g=X^2+C (g.coeff 1)*X+C (g.coeff 0) := by
  have upper : (X^2+C (g.coeff 1)*X+C (g.coeff 0)).natDegree≤2 := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  have two := monic.coeff_natDegree
  rw [nd] at two
  apply (Polynomial.ext_iff_natDegree_le nd.le upper).mpr
  intro n hn
  interval_cases n <;> simp [coeff_C_mul,coeff_X,coeff_X_pow,two]

theorem actual {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) :
    Irreducible ((weilPolynomial p a b).map (Int.castRingHom ℚ)) := by
  let f := (weilPolynomial p a b).map (Int.castRingHom ℚ)
  let i : ℚ→+*ℂ := algebraMap ℚ ℂ
  have fMonic : f.Monic := (monicQuartic p a b).1.map _
  have fDeg : f.natDegree=4 := by
    dsimp only [f]
    have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    rw [natDegree_map_eq_of_injective inj]
    exact (monicQuartic p a b).2
  have fOne : f≠1 := by intro e; rw [e,natDegree_one] at fDeg; omega
  refine (fMonic.irreducible_iff_lt_natDegree_lt fOne).mpr ?_
  intro g gm size div
  rw [Finset.mem_Ioc,fDeg] at size
  have gshape : g.natDegree=1 ∨ g.natDegree=2 := by omega
  have fMap : f.map i=(weilPolynomial p a b).map (Int.castRingHom ℂ) := by
    simp only [f,map_map]
    congr 1
  have rootOfF {z : ℂ} (groot : (g.map i).eval z=0) :
      (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) z=0 := by
    have rootF := eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd i div) groot
    rw [fMap,eval_map] at rootF
    exact rootF
  rcases gshape with linear|quadratic
  · let u := -(g.coeff 0)
    have groot : (g.map i).eval (u:ℂ)=0 := by
      rw [gm.eq_X_add_C linear]
      simp [u,i]
    exact noRealRoot large box (u:ℝ) (by exact_mod_cast rootOfF groot)
  · have d : (g.map i).degree≠0 := by
      rw [degree_map_eq_of_injective i.injective,degree_eq_natDegree gm.ne_zero,quadratic]
      decide
    obtain ⟨z,rz⟩ := IsAlgClosed.exists_root _ d
    have hroot := rootOfF rz
    have hIm := nonreal large box hroot
    have htr := traceRoot large box hroot
    have form : z^2+(g.coeff 1:ℂ)*z+(g.coeff 0:ℂ)=0 := by
      rw [IsRoot,monicTwoShape gm quadratic] at rz
      simpa [i] using rz
    have im := congrArg Complex.im form
    simp only [pow_two,Complex.add_im,Complex.mul_im,Complex.ratCast_im,Complex.ratCast_re,
      zero_mul,add_zero,zero_add,Complex.zero_im] at im
    have imFact : z.im*(2*z.re+(g.coeff 1:ℝ))=0 := by linear_combination im
    have char : 2*z.re=-(g.coeff 1:ℝ) := by
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp imFact).resolve_left hIm)
    rw [char] at htr
    have rationalTrace : (-(g.coeff 1))^2-(a:ℚ)*(-(g.coeff 1))+(b:ℚ)=0 := by exact_mod_cast htr
    have square : ((a:ℚ)+2*g.coeff 1)^2=(deltaOne a b:ℚ) := by
      simp only [deltaOne,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
      linear_combination 4*rationalTrace
    exact regular (rationalSquareInteger square)

end LPPWeilIrreducible
#print axioms LPPWeilIrreducible.actual
