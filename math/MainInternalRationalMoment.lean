module

public import MainInternalRationalGrid

@[expose] public section

/-! Astra 6.2. Original rational and finite field-root moments in every main internal box. -/
noncomputable section
namespace MainInternalRationalMoment
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthOwnRationalPopulation (timeTop mesh meshRanges)
open MainInternalRational FifthChildRationalGrid
open scoped Classical BigOperators Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

def principal (q y M V Q : ℕ) :=
  OriginalSmoothRationalGrid.reference Q q (childNumerators q y M V) (childDenominatorsAt q V)

theorem principalCap {q y M V Q : ℕ} (M32 : 32≤M) (q4 : 4≤q) (qp : q.Prime) (hQ : Q∈fieldPrimes M) :
    principal q y M V Q≤2*childReference q y M V := by
  have Qlo := (fieldPrimeData hQ).2.1
  have h : (M:ℝ)≤(3/2:ℝ)*(Q.totient:ℝ) := by
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    have x : 2*(M:ℝ)≤3*((Q-1:ℕ):ℝ) := by exact_mod_cast (show 2*M≤3*(Q-1) by omega)
    linarith only [x]
  have kq : (q:ℝ)≤(4/3:ℝ)*(q.totient:ℝ) := by
    rw [Nat.totient_prime qp]
    have x : 3*(q:ℝ)≤4*((q-1:ℕ):ℝ) := by exact_mod_cast (show 3*q≤4*(q-1) by omega)
    linarith only [x]
  have mP : (0:ℝ)<M := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have qT : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp.pos)
  have prod := mul_le_mul kq h mP.le (mul_nonneg (by norm_num : (0:ℝ)≤4/3) qT.le)
  unfold principal OriginalSmoothRationalGrid.reference childReference
  rw [div_div]
  have d : (q:ℝ)*M/2≤(q.totient:ℝ)*Q.totient := by nlinarith only [prod]
  exact (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_pos (mul_pos (Nat.cast_pos.mpr qp.pos) mP) (by norm_num)) d).trans_eq (by ring)

def boxCount (q y M V Q r : ℕ) (s : ZMod q) : ℝ := (childBox q y M V Q r s).card

theorem finiteOriginal {C : ℝ} {q y M V : ℕ} [Fact q.Prime] (q4 : 4≤q) (M32 : 32≤M)
    (env : 0<envSize M) (rp : 0<childReference q y M V)
    (allow : ∀Q∈fieldPrimes M,childAllowance C q M V Q≤childReference q y M V/4)
    (energy : ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(childExcess C q y M V Q t)^2)≤residualPrice q y M V)
    (fail : failureBound q y M V≤1) :
    markedMean q M (fun Q r s => (boxCount q y M V Q r s)^2)≤11*(childReference q y M V)^2 := by
  let m := childReference q y M V
  let E := fun Q r s => childExcess C q y M V Q (r,s)
  have d0 : 0<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have err : markedMean q M (fun Q r s => (E Q r s)^2)≤(m/4)^2 := by
    rw [markedMeanSum]
    let t := (∑Q∈fieldPrimes M,∑x∈allowedLabels q M Q,(childExcess C q y M V Q x)^2)
    change t/(envSize M*(q:ℝ))≤(m/4)^2
    apply (div_le_iff₀ (mul_pos env qp)).mpr
    apply (mul_le_mul_iff_right₀ d0).mp
    have h := (div_le_iff₀ (mul_pos (mul_pos (mul_pos d0 env) qp) (sq_pos_of_pos (div_pos rp (by norm_num : (0:ℝ)<4))))).mp fail
    apply energy.trans
    change residualPrice q y M V≤1*(((3*M/4:ℕ):ℝ)*envSize M*(q:ℝ)*(m/4)^2) at h
    exact h.trans_eq (by ring)
  have cap (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) :
      (boxCount q y M V Q r s)^2≤2*((9/4:ℝ)*m)^2+2*(E Q r s)^2 := by
    let T := boxCount q y M V Q r s
    let h := principal q y M V Q
    let A := childAllowance C q M V Q
    have ex : |T-h|-A≤E Q r s := by
      dsimp only [T,boxCount]
      rw [←childBoxCount hQ hr s hs]
      exact le_max_left _ _
    have p : T≤9/4*m+E Q r s := by
      have p : h≤2*m := principalCap M32 q4 Fact.out hQ
      have a : A≤m/4 := allow Q hQ
      linarith only [ex,p,a,le_abs_self (T-h)]
    have b := pow_le_pow_left₀ (Nat.cast_nonneg _ : 0≤T) p 2
    change T^2≤2*((9/4:ℝ)*m)^2+2*(E Q r s)^2
    change T^2≤(9/4*m+E Q r s)^2 at b
    nlinarith only [b,sq_nonneg ((9/4:ℝ)*m-E Q r s)]
  have L := markedMono q M _ _ cap
  rw [markedAdd,markedScale q M 2 (fun Q r s => (E Q r s)^2)] at L
  have cn := markedConst q M env (show 0≤2*((9/4:ℝ)*m)^2 by positivity)
  exact L.trans ((add_le_add cn (mul_le_mul_of_nonneg_left err (by norm_num : (0:ℝ)≤2))).trans (by change 2*((9/4:ℝ)*m)^2+2*(m/4)^2≤11*m^2;nlinarith only [sq_nonneg m]))

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,baseBits N≤e → e≤firstBits N → (qp : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (by letI : Fact q.Prime := ⟨qp⟩
        exact markedMean q (M N) (fun Q r s => (boxCount q (y N) (M N) (internalWidth N e) Q r s)^2)≤
          11*(childReference q (y N) (M N) (internalWidth N e))^2) := by
  obtain ⟨C,C0,energ⟩ := childResidual grh
  filter_upwards [MainInternalRationalLaw.allowances rh C0,MainInternalRationalLaw.residual rh,
    MainInternalRationalLaw.guards,MainInternalRational.referenceFloor rh,baseTop.eventually_ge_atTop 32,
    FifthIncomingPooledBudget.parentDenominatorLower rh,timeTop.eventually_ge_atTop 1] with N allw res gd floor base many h1
  intro e q lo hi qp qlo qhi
  letI : Fact q.Prime := ⟨qp⟩
  obtain ⟨a,b,c,_⟩ := gd e q hi qhi
  have al := allw e q lo hi qp qlo qhi 1 zero_lt_one (by rw [log_one];linarith only [h1])
  simp only [one_pow,mul_one] at al
  exact finiteOriginal ((by decide : 4≤32).trans (base.trans qlo)) many.1 many.2.2.1
    ((exp_pos _).trans_le (floor e q lo hi qp qlo qhi)) al (energ q _ _ _ ((by decide : 0<32).trans_le many.1) a b c)
    ((res e q lo hi qp qlo qhi).trans (exp_le_one_iff.mpr (by linarith only [h1])))

end MainInternalRationalMoment
#print axioms MainInternalRationalMoment.original
