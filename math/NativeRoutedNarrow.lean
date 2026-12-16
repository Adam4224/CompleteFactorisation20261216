module

public import NativeRoutedRelativeEnergy
public import NativeWeightedRoutedTight
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. The displayed twentieth-radius event on the actual list law. -/
noncomputable section
namespace NativeRoutedNarrow
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeWeightedPooledCentre (primeBias)
open FifthIncomingPublic (markedMean marked)
open private markedAdd markedScale from FifthIncomingPublic
open scoped Classical Topology BigOperators
set_option maxRecDepth 17500
set_option maxHeartbeats 6500000

def fail (c x : ℝ) : ℝ := if c/20 < |x| then 1 else 0

def rationalFail (c x : ℝ) : ℝ := if c/128 < |x| then 1 else 0

def proxyFail (s x : ℝ) : ℝ := if s/64 < |x-s| then 1 else 0

def residualFail (c x : ℝ) : ℝ := if c/256 < |x| then 1 else 0

theorem combine {c a W S U R Z : ℝ} (c0 : 0≤c) (a2 : a≤2) (decode : Z=U+R)
    (geometry : |S-W|≤W/1024) :
    fail c (Z-c*a) ≤ rationalFail c (W-c*a)+proxyFail S U+residualFail c R := by
  unfold fail rationalFail proxyFail residualFail
  by_cases observed : c/20 < |Z-c*a|
  · rw [if_pos observed]
    by_cases rational : c/128 < |W-c*a|
    · rw [if_pos rational]
      split <;> split <;> norm_num
    by_cases scalar : S/64 < |U-S|
    · rw [if_neg rational,if_pos scalar]
      split <;> norm_num
    by_cases residue : c/256 < |R|
    · simp only [if_neg rational,if_neg scalar,if_pos residue,zero_add,le_refl]
    exfalso
    have w : W≤(257/128:ℝ)*c := by
      have x := (le_abs_self (W-c*a)).trans (le_of_not_gt rational)
      have y := mul_le_mul_of_nonneg_left a2 c0
      linarith only [x,y]
    have s : S≤(1025/1024:ℝ)*W := by
      have x := (le_abs_self (S-W)).trans geometry
      linarith only [x]
    have ws := s.trans (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ)≤1025/1024))
    have tri : |Z-c*a|≤|R|+|U-S|+|S-W|+|W-c*a| := by
      rw [show Z-c*a=((R+(U-S))+(S-W))+(W-c*a) by rw [decode];ring]
      exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    have ss := div_le_div_of_nonneg_right ws (by norm_num : (0:ℝ)≤64)
    have sg := div_le_div_of_nonneg_right w (by norm_num : (0:ℝ)≤1024)
    have bound := add_le_add (add_le_add (add_le_add (le_of_not_gt residue)
      ((le_of_not_gt scalar).trans ss)) (geometry.trans sg)) (le_of_not_gt rational)
    have cst : (1/256:ℝ)+(1025/1024)*(257/128)/64+(257/128)/1024+1/128≤1/20 := by norm_num
    have paid : c/256+((1025/1024:ℝ)*((257/128:ℝ)*c))/64+((257/128:ℝ)*c)/1024+c/128≤c/20 := by
      have i := mul_le_mul_of_nonneg_right cst c0
      convert i using 1 <;> ring
    exact not_le_of_gt observed (tri.trans (bound.trans paid))
  · rw [if_neg observed]
    split <;> split <;> split <;> norm_num

private theorem squareBound {c R : ℝ} (p : 0<c) : residualFail c R≤(65536/c^2)*R^2 := by
  unfold residualFail
  split
  · rename_i far
    have q := pow_le_pow_left₀ (div_nonneg p.le (by norm_num : (0:ℝ)≤256)) far.le 2
    rw [sq_abs,div_pow] at q
    have u := (div_le_iff₀ (show (0:ℝ)<256^2 by norm_num)).mp q
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos p)).mpr
    simpa only [one_mul,show (256:ℝ)^2=65536 by norm_num,mul_comm (R^2)] using u
  · positivity

theorem rationalScale {b a r : ℝ} (bp : 0<b) :
    rationalFail (b*a) (b*r)=if a/128 < |r| then 1 else 0 := by
  unfold rationalFail
  rw [abs_mul,abs_of_pos bp,show b*a/128=b*(a/128) by ring]
  have h : b*(a/128) < b*|r| ↔ a/128 < |r| := mul_lt_mul_iff_right₀ bp
  by_cases t : a/128 < |r|
  · rw [if_pos (h.mpr t),if_pos t]
  · rw [if_neg (fun ht=>t (h.mp ht)),if_neg t]

theorem raw {d q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form d)
    (M32 : 32≤M) (c m ω : ℝ) (mp : 0<m) (ωp : 0<ω) (cl : ω*m≤c)
    (Z S U W R : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) (pW pU pR : ℝ) (pR0 : 0≤pR)
    (decomp : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s xs,xs.length=d → marked Q r (f Q r) s xs →
      Z Q r s xs=U Q r s xs+R Q r s xs ∧ |S Q r s xs-W Q r s xs|≤W Q r s xs/1024)
    (hW : markedMean u M f (fun Q r s xs=>rationalFail c (W Q r s xs-c*primeBias M Q))≤pW)
    (hU : markedMean u M f (fun Q r s xs=>proxyFail (S Q r s xs) (U Q r s xs))≤pU)
    (hR : markedMean u M f (fun Q r s xs=>(R Q r s xs)^2)≤pR*m^2) :
    markedMean u M f (fun Q r s xs=>fail c (Z Q r s xs-c*primeBias M Q))≤pW+pU+(65536/ω^2)*pR := by
  have c0 : 0<c := (mul_pos ωp mp).trans_le cl
  have e := MainRoutedEarlyExcess.orderedCompleteLength u M f
    (fun Q r s xs=>fail c (Z Q r s xs-c*primeBias M Q))
    (fun Q r s xs=>rationalFail c (W Q r s xs-c*primeBias M Q)+proxyFail (S Q r s xs) (U Q r s xs)+residualFail c (R Q r s xs))
    (fun Q hQ r hr s xs len hit=>by
      have ⟨eq,geo⟩ := decomp Q hQ r hr s xs len hit
      exact combine c0.le (NativeJointRoutedBound.bias M32 hQ).2 eq geo)
  rw [markedAdd,markedAdd] at e
  have z := MainRoutedEarlyExcess.orderedCompleteLength u M f
    (fun Q r s xs=>residualFail c (R Q r s xs))
    (fun Q r s xs=>(65536/c^2)*(R Q r s xs)^2)
    (fun _ _ _ _ _ _ _ _=>squareBound c0)
  rw [markedScale] at z
  have a : m^2/c^2≤1/ω^2 := by
    have h : m/c≤1/ω := (div_le_div_iff₀ c0 ωp).mpr (by simpa only [one_mul,mul_comm m] using cl)
    have k := pow_le_pow_left₀ (div_nonneg mp.le c0.le) h 2
    rwa [div_pow,div_pow,one_pow] at k
  have paid : (65536/c^2)*(pR*m^2)≤(65536/ω^2)*pR := calc
    _ = (65536*pR)*(m^2/c^2) := by ring
    _ ≤ (65536*pR)*(1/ω^2) := mul_le_mul_of_nonneg_left a (mul_nonneg (by norm_num) pR0)
    _ = _ := by ring
  exact e.trans (add_le_add (add_le_add hW hU)
    (z.trans ((mul_le_mul_of_nonneg_left hR (div_nonneg (by norm_num) (sq_nonneg c))).trans paid)))

theorem normalizedPrice (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀x mass : ℝ,(1:ℝ)/8≤mass → x≤C*(D N)^(-7*B N) → x/mass≤(D N)^(-6*B N) := by
  filter_upwards [IntegerInputScales.schedule 2,geometry,Dtop.eventually_ge_atTop (8*C)] with N sch geo big
  intro x mass massLo h
  refine (div_le_iff₀ ((by norm_num : (0:ℝ)<1/8).trans_le massLo)).mpr ?_
  have d := zero_lt_one.trans_le geo.1
  have one := sch.2.2.2.2.1
  have b : 8*C≤(D N)^(B N) := big.trans ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le geo.1 one))
  have a := mul_le_mul_of_nonneg_right b (rpow_nonneg d.le (-7*B N))
  have eq : (D N)^(B N)*(D N)^(-7*B N)=(D N)^(-6*B N) := by rw [←rpow_add d];congr 1;ring
  rw [eq] at a
  have price := mul_le_mul_of_nonneg_left massLo (rpow_nonneg d.le (-6*B N))
  exact h.trans (by linarith only [a,price])

end NativeRoutedNarrow
