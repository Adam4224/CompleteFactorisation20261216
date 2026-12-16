module

public import MainInternalRationalMoment
public import MainInternalRationalGrid
public import OriginalMainRootedResidual
public import OriginalWeightedExcess
public import OriginalUniformBandMix

@[expose] public section

/-! Astra 6.2. The rational diagonal and near-pair prices on the actual
main field and admissible residue draws, including deficient fibres. -/
noncomputable section
namespace OriginalMainWeightedAggregate

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthChildRationalGrid MainInternalRational MainInternalRationalMoment
open scoped Topology BigOperators Classical

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

theorem rationalPrices (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,baseBits N≤e → e≤firstBits N → (pr : q.Prime) →
    2^baseBits N≤q → q≤2^e →
    (by
      letI : Fact q.Prime := ⟨pr⟩
      let V := internalWidth N e
      let m := childReference q (y N) (M N) V
      exact markedMean q (M N) (boxCount q (y N) (M N) V)≤6*m ∧
        markedMean q (M N) (fun Q r s => (boxCount q (y N) (M N) V Q r s)^2)≤11*m^2 ∧
        markedMean q (M N) (MainInternalRationalGrid.slopeClose N e q)≤
          13*(2*(1048577:ℝ)^2+2)*m^2/(ShortDescent.angleBins N:ℝ)) := by
  obtain ⟨_,_,thin⟩ := MainInternalRationalGrid.slopes rh grh
  filter_upwards [MainInternalRationalMoment.original rh grh,thin,MainInternalRational.referenceFloor rh,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N second thin floor plenty
  intro e q lo hi pr qlo qhi
  letI : Fact q.Prime := ⟨pr⟩
  let V := internalWidth N e
  let m := childReference q (y N) (M N) V
  let count := boxCount q (y N) (M N) V
  have mp : 0<m := (exp_pos _).trans_le (floor e q lo hi pr qlo qhi)
  have env : 0<envSize (M N) := plenty.2.2.1
  have second' := second e q lo hi pr qlo qhi
  have first : markedMean q (M N) count≤6*m := by
    have c := markedMono q (M N) count (fun Q r s => (1/(2*m))*(count Q r s)^2+m/2)
      (fun Q _ r _ s _ => by
        let x := count Q r s
        change x≤(1/(2*m))*x^2+m/2
        rw [show (1/(2*m))*x^2+m/2=(x^2+m^2)/(2*m) by field_simp [mp.ne'] <;> ring]
        exact (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) mp)).mpr (by nlinarith only [sq_nonneg (x-m)]))
    rw [markedAdd,markedScale] at c
    apply c.trans
    have one := markedConst q (M N) env (half_pos mp).le
    have p := mul_le_mul_of_nonneg_left second' (show 0≤1/(2*m) by positivity)
    have e : (1/(2*m))*(11*m^2)=11*m/2 := by field_simp [mp.ne'] <;> ring
    rw [e] at p
    linarith only [one,p]
  exact ⟨first,second',(thin e q lo hi pr qlo qhi).2.2⟩

/-- The sharper fixed-polynomial separated allowance still leaves the
full original error exponent after integrating all close ordered pairs. -/
theorem offDiagonalWith (C K M₂ : ℝ) (C0 : 0≤C) (K0 : 0≤K) (pos : 0≤M₂) :
    ∀ᶠ N : ℕ in atTop,
    3*(13*(2*(1048577:ℝ)^2+2)*(D N)^C/(ShortDescent.angleBins N:ℝ)+
      M₂*((D N)^(-8*B N+K)+(D N)^(-8*B N)))≤(D N)^(-7*B N) := by
  let A : ℝ := 13*(2*(1048577:ℝ)^2+2)
  filter_upwards [OriginalWeightedExcess.meshPrices 8 C 1 (by norm_num) C0 (by norm_num),
    OriginalWeightedExcess.reserveTop.eventually_ge_atTop (K+1),
    Dtop.eventually_ge_atTop (max 2 (3*(A+2*M₂)))] with N mesh reserve large
  let d := D N
  let b := B N
  have d1 : 1≤d := (by norm_num : (1:ℝ)≤2).trans ((le_max_left _ _).trans large)
  have dp := zero_lt_one.trans_le d1
  have Ap : 0≤A := by dsimp only [A]; positivity
  have close := mul_le_mul_of_nonneg_left mesh.2.1 (mul_nonneg Ap (rpow_nonneg dp.le C))
  change A*d^C*(1/(ShortDescent.angleBins N:ℝ))≤A*d^C*d^(-(8*b+C)) at close
  have cancel : d^C*d^(-(8*b+C))=d^(-8*b) := by
    rw [←rpow_add dp]
    congr 1
    ring
  have close' : A*d^C/(ShortDescent.angleBins N:ℝ)≤A*d^(-8*b) := by
    calc
      _ = A*d^C*(1/(ShortDescent.angleBins N:ℝ)) := by ring
      _ ≤ A*d^C*d^(-(8*b+C)) := close
      _ = A*(d^C*d^(-(8*b+C))) := mul_assoc _ _ _
      _ = _ := congrArg (fun x => A*x) cancel
  have far := rpow_le_rpow_of_exponent_le d1 (show -8*b≤ -8*b+K by linarith only [K0])
  have near := mul_le_mul_of_nonneg_left far Ap
  have right : 3*(A+2*M₂)≤d := (le_max_right _ _).trans large
  have pc := mul_le_mul_of_nonneg_right right (rpow_nonneg dp.le (-8*b+K))
  have eq : d*d^(-8*b+K)=d^(-8*b+K+1) := by
    have one := (rpow_add dp 1 (-8*b+K)).symm
    rw [rpow_one] at one
    exact one.trans (by congr 1; ring)
  have last := rpow_le_rpow_of_exponent_le d1 (show -8*b+K+1≤ -7*b by change K+1≤b at reserve;linarith only [reserve])
  rw [eq] at pc
  change 3*(A*d^C/(ShortDescent.angleBins N:ℝ)+M₂*(d^(-8*b+K)+d^(-8*b)))≤d^(-7*b)
  have spread : 3*(A+2*M₂)*d^(-8*b+K)≤d^(-7*b) := pc.trans last
  nlinarith only [close',mul_le_mul_of_nonneg_left far pos,near,spread]

theorem offDiagonal (C K : ℝ) (C0 : 0≤C) (K0 : 0≤K) :
    ∀ᶠ N : ℕ in atTop,
    3*(13*(2*(1048577:ℝ)^2+2)*(D N)^C/(ShortDescent.angleBins N:ℝ)+
      11*((D N)^(-8*B N+K)+(D N)^(-8*B N)))≤(D N)^(-7*B N) :=
  offDiagonalWith C K 11 C0 K0 (by norm_num)

/-- Singletons may be charged with the squared sum of their actual
band weights. No one-point distribution estimate is needed there. -/
theorem singleton (C : ℝ) (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀{ι : Type} (J : Finset ι) (a b : ι→ℝ) (q m : ℝ),
    0<q → 0<m → (∀j∈J,0≤a j) → (∀j∈J,exp ((2/1000:ℝ)*H N)≤m*b j) →
    (∑j∈J,a j*b j)≤(D N)^C/(q*m) →
    3*(∑j∈J,a j)^2≤(D N)^(-7*B N)/q^2 := by
  filter_upwards [OriginalWeightedExcess.exponentialReserve 7 (2*C+1) (4/1000)
    (by norm_num) (by linarith only [C0]) (by norm_num),Dtop.eventually_ge_atTop 3,geometry]
    with N vanish D3 geo
  intro ι J a b q m qp mp az floor total
  let E := exp ((2/1000:ℝ)*H N)
  let A := ∑j∈J,a j
  let P := (D N)^C
  have Ep := exp_pos ((2/1000:ℝ)*H N)
  have Dp := zero_lt_one.trans_le geo.1
  have A0 : 0≤A := sum_nonneg az
  have sum := sum_le_sum (s:=J) (fun j hj => mul_le_mul_of_nonneg_left (floor j hj) (az j hj))
  simp only [←mul_sum,←sum_mul] at sum
  have eq : (∑i∈J,a i*(m*b i))=m*(∑i∈J,a i*b i) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  rw [eq] at sum
  have weight := (mul_le_mul_of_nonneg_left total mp.le).trans_eq (show m*(P/(q*m))=P/q by
    field_simp [mp.ne',qp.ne'] <;> ring)
  have charge : A≤P/(q*E) := by
    rw [←div_div]
    exact (le_div_iff₀ Ep).mpr (sum.trans weight)
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A0 charge 2) (by norm_num : (0:ℝ)≤3)
  have eq : 3*(P/(q*E))^2=3*((D N)^(2*C)*exp (-(4/1000:ℝ)*H N))/q^2 := by
    have e : E^2=exp ((4/1000:ℝ)*H N) := by
      dsimp only [E];rw [pow_two,←exp_add];congr 1;ring
    have p : P^2=(D N)^(2*C) := by dsimp only [P];rw [pow_two,←rpow_add Dp];congr 1;ring
    rw [div_pow,mul_pow,p,e,show -(4/1000:ℝ)*H N=-(4/1000*H N) by ring,exp_neg]
    field_simp [qp.ne',exp_ne_zero _] <;> ring
  rw [eq] at z
  apply z.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg q)
  have bound := mul_le_mul_of_nonneg_right D3
    (mul_nonneg (rpow_nonneg Dp.le (2*C)) (exp_pos (-(4/1000:ℝ)*H N)).le)
  apply bound.trans
  have win := mul_le_mul_of_nonneg_left vanish (mul_nonneg Dp.le (rpow_nonneg Dp.le (2*C)))
  have id : D N*((D N)^(2*C)*(D N)^(-(7*B N+(2*C+1))))=(D N)^(-7*B N) := by
    calc
      _ = (D N)^(1:ℝ)*((D N)^(2*C)*(D N)^(-(7*B N+(2*C+1)))) := by rw [rpow_one]
      _ = (D N)^(1+(2*C+ -(7*B N+(2*C+1)))) := by rw [←rpow_add Dp,←rpow_add Dp]
      _ = _ := by congr 1;ring
  simpa only [mul_assoc,id] using win

/-- Split the actual conditional coefficient square along the same
slope test used by the input rational grid. The close-pair count is the
exact ordered-pair count of that rational population. -/
theorem squareByPairs {d : ℕ} (J : ℕ) (E : ((Fin d→ℤ)→ℝ)→ℝ)
    (S : Finset (ℕ×ℕ)) (f : (ℕ×ℕ)→(Fin d→ℤ)→ℝ) (a b c : ℝ)
    (sumLaw : ∀(T : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (g : ((ℕ×ℕ)×(ℕ×ℕ))→(Fin d→ℤ)→ℝ),
      E (fun x => ∑p∈T,g p x)=∑p∈T,E (g p))
    (c0 : 0≤c)
    (diag : ∀v∈S,E (fun x => f v x*f v x)≤a)
    (near : ∀v∈S,∀w∈S,FifthChildSlopeGrid.close J v w →
      E (fun x => f v x*f w x)≤b)
    (far : ∀v∈S,∀w∈S,v≠w → 1/(J:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      E (fun x => f v x*f w x)≤c) :
    E (fun x => (∑v∈S,f v x)^2)≤
      a*S.card+b*(FifthChildSlopeGrid.pairSet J S).card+c*(S.card:ℝ)^2 := by
  let nearSet := FifthChildSlopeGrid.pairSet J S
  have eq : (fun x => (∑v∈S,f v x)^2)=(fun x => ∑p∈(S ×ˢ S),f p.1 x*f p.2 x) := by
    funext x
    rw [pow_two,Finset.sum_product,sum_mul]
    simp only [mul_sum]
  rw [eq,sumLaw]
  have part (p : (ℕ×ℕ)×(ℕ×ℕ)) (hp : p∈(S ×ˢ S)) :
      E (fun x => f p.1 x*f p.2 x)≤
        (if p.1=p.2 then a else 0)+(if p∈nearSet then b else 0)+c := by
    obtain ⟨hv,hw⟩ := mem_product.mp hp
    by_cases h : p.1=p.2
    · have per := diag p.1 hv
      have no : p∉nearSet := fun z => (mem_filter.mp z).2.1 h
      rw [if_pos h,if_neg no,add_zero,←h]
      exact per.trans (le_add_of_nonneg_right c0)
    · by_cases l : FifthChildSlopeGrid.close J p.1 p.2
      · have yes : p∈nearSet := mem_filter.mpr ⟨hp,l⟩
        simp only [if_neg h,if_pos yes,zero_add]
        exact (near _ hv _ hw l).trans (le_add_of_nonneg_right c0)
      · have no : p∉nearSet := fun p => l (mem_filter.mp p).2
        have gap : 1/(J:ℝ)≤|(p.2.1:ℝ)/p.2.2-(p.1.1:ℝ)/p.1.2| :=
          le_of_not_gt (fun z => l ⟨h,z⟩)
        simpa only [if_neg h,if_neg no,zero_add] using far _ hv _ hw h gap
  apply (sum_le_sum part).trans_eq
  rw [sum_add_distrib,sum_add_distrib]
  have cd : (∑p∈(S ×ˢ S),if p.1=p.2 then a else 0)=a*S.card := by
    rw [Finset.sum_product]
    calc
      _ = ∑_v∈S,a := by
        apply sum_congr rfl
        intro v hv
        rw [sum_eq_single v]
        · simp
        · intro w _ nw
          exact if_neg (Ne.symm nw)
        · exact fun bad => (bad hv).elim
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  have cn : (∑p∈(S ×ˢ S),if p∈nearSet then b else 0)=b*nearSet.card := by
    rw [←sum_filter]
    have equiv : ((S ×ˢ S)).filter (·∈nearSet)=nearSet := by
      ext p
      rw [mem_filter]
      exact ⟨And.right,fun hp => ⟨(mem_filter.mp hp).1,hp⟩⟩
    rw [equiv,sum_const,nsmul_eq_mul,mul_comm]
  rw [cd,cn,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,pow_two]
  dsimp only [nearSet]
  ring

theorem conditionalSquare {d : ℕ} (j σ J : ℕ) (R : Set (Fin d→ℤ))
    (S : Finset (ℕ×ℕ)) (f : (ℕ×ℕ)→(Fin d→ℤ)→ℝ) (a b c : ℝ)
    (c0 : 0≤c)
    (diag : ∀v∈S,OriginalSignedRootTape.finiteMean j σ R (fun x => f v x*f v x)≤a)
    (near : ∀v∈S,∀w∈S,FifthChildSlopeGrid.close J v w →
      OriginalSignedRootTape.finiteMean j σ R (fun x => f v x*f w x)≤b)
    (far : ∀v∈S,∀w∈S,v≠w → 1/(J:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      OriginalSignedRootTape.finiteMean j σ R (fun x => f v x*f w x)≤c) :
    OriginalSignedRootTape.finiteMean j σ R (fun x => (∑v∈S,f v x)^2)≤
      a*S.card+b*(FifthChildSlopeGrid.pairSet J S).card+c*(S.card:ℝ)^2 :=
  squareByPairs J _ S f a b c (OriginalUniformBandMix.rootMeanSum j σ R) c0 diag near far

private theorem singletonMean {d σ j : ℕ} (σp : 0<σ) (jp : 0<j) (R : Set (Fin d→ℤ))
    (rp : 0<OriginalSignedRootTape.finiteMass j σ R) (S : Finset (ℕ×ℕ)) (small : S.card≤1)
    (f : (ℕ×ℕ)→(Fin d→ℤ)→ℝ) (bounded : ∀v∈S,∀x,|f v x|≤1) :
    OriginalSignedRootTape.finiteMean j σ R (fun x => (∑v∈S,f v x)^2)≤1 := by
  unfold OriginalSignedRootTape.finiteMean
  apply (div_le_iff₀ rp).mpr
  rw [one_mul]
  change FifthOwnFieldCount.finiteMean σ j d (R.indicator (fun x => (∑v∈S,f v x)^2))≤
    FifthOwnFieldCount.finiteMean σ j d (R.indicator (fun _ => 1))
  apply FifthOwnFieldCount.meanMono σp jp
  intro x
  by_cases hit : x∈R
  · rw [Set.indicator_of_mem hit,Set.indicator_of_mem hit]
    have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=S) (fun v hv => bounded v hv x))
    rw [sum_const,nsmul_eq_mul,mul_one] at h
    have cast : (S.card:ℝ)≤1 := by exact_mod_cast small
    have z := h.trans cast
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) z 2).trans_eq (one_pow 2)
  · rw [Set.indicator_of_notMem hit,Set.indicator_of_notMem hit]

/-- Integrate the conditional square over the original main rational
environment. On singleton fibres the matched tape contributes at most
its mass, and the main angular mesh pays both terms off the diagonal. -/
theorem originalSquare (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C K : ℝ) (C0 : 0≤C) (K0 : 0≤K) :
    ∀ᶠ N : ℕ in atTop,∀e q j σ d : ℕ,baseBits N≤e → e≤firstBits N → (pr : q.Prime) →
    2^baseBits N≤q → q≤2^e → 0<σ → 0<j → ∀b : ℝ,0≤b →
    ∀(R : ℕ→ℕ→ZMod q→Set (Fin d→ℤ)) (f : ℕ→ℕ→ZMod q→(ℕ×ℕ)→(Fin d→ℤ)→ℝ),
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let S := fun Q r s => childBox q (y N) (M N) V Q r s
    let Hq := fun Q r s => OriginalSignedRootTape.finiteMean j σ (R Q r s)
    let W := fun Q r s => (q:ℝ)*OriginalSignedRootTape.finiteMass j σ (R Q r s)
    let Dp := (D N)^C
    let η := (D N)^(-8*B N+K)+(D N)^(-8*B N)
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s,admissible q Q r s →
      0<OriginalSignedRootTape.finiteMass j σ (R Q r s) ∧ W Q r s≤3) →
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s,admissible q Q r s → ∀v∈S Q r s,∀x,|f Q r s v x|≤1) →
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s,admissible q Q r s → 1<(S Q r s).card →
      ∀v∈S Q r s,Hq Q r s (fun x => f Q r s v x*f Q r s v x)≤Dp*b) →
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s,admissible q Q r s → ∀v∈S Q r s,∀w∈S Q r s,
      FifthChildSlopeGrid.close (ShortDescent.angleBins N) v w →
      Hq Q r s (fun x => f Q r s v x*f Q r s w x)≤Dp*b^2) →
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s,admissible q Q r s → ∀v∈S Q r s,∀w∈S Q r s,v≠w →
      1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      Hq Q r s (fun x => f Q r s v x*f Q r s w x)≤η*b^2) →
    letI : Fact q.Prime := ⟨pr⟩
    markedMean q (M N) (fun Q r s => W Q r s*Hq Q r s (fun x => (∑v∈S Q r s,f Q r s v x)^2))≤
      3+18*Dp*(m*b)+(D N)^(-7*B N)*(m*b)^2 := by
  filter_upwards [rationalPrices rh grh,offDiagonal C K C0 K0,
    FifthIncomingPooledBudget.parentDenominatorLower rh,geometry] with N counts budget plenty geom
  intro e q j σ d lo hi pr qlo qhi σp jp b b0 R f V m S Hq W Dp η mass units diag near far
  letI : Fact q.Prime := ⟨pr⟩
  let cnt := boxCount q (y N) (M N) V
  let nearCnt := MainInternalRationalGrid.slopeClose N e q
  let K₀ : ℝ := 13*(2*(1048577:ℝ)^2+2)
  have d0 : 0≤Dp := rpow_nonneg (zero_le_one.trans geom.1) _
  have η0 : 0≤η := add_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) (rpow_nonneg (zero_le_one.trans geom.1) _)
  have z := counts e q lo hi pr qlo qhi
  have p := markedMono q (M N) (fun Q r s => W Q r s*Hq Q r s (fun x => (∑v∈S Q r s,f Q r s v x)^2))
    (fun Q r s => 3+3*(Dp*b)*cnt Q r s+3*(Dp*b^2)*nearCnt Q r s+3*(η*b^2)*(cnt Q r s)^2) (fun Q hQ r hr s hs => by
      change W Q r s*Hq Q r s (fun x => (∑v∈S Q r s,f Q r s v x)^2)≤
        3+3*(Dp*b)*cnt Q r s+3*(Dp*b^2)*nearCnt Q r s+3*(η*b^2)*(cnt Q r s)^2
      have ⟨mp,cap⟩ := mass Q hQ r hr s hs
      have w0 : 0≤W Q r s := mul_nonneg (Nat.cast_nonneg q) mp.le
      by_cases size : (S Q r s).card≤1
      · have u := singletonMean σp jp (R Q r s) mp (S Q r s) size (f Q r s) (units Q hQ r hr s hs)
        have final := (mul_le_mul_of_nonneg_left u w0).trans (by simpa only [mul_one] using cap)
        apply final.trans
        have c0 : 0≤cnt Q r s := Nat.cast_nonneg _
        have n0 : 0≤nearCnt Q r s := Nat.cast_nonneg _
        nlinarith only [mul_nonneg (mul_nonneg d0 b0) c0,mul_nonneg (mul_nonneg d0 (sq_nonneg b)) n0,
          mul_nonneg (mul_nonneg η0 (sq_nonneg b)) (sq_nonneg (cnt Q r s))]
      · have w := conditionalSquare j σ (ShortDescent.angleBins N) (R Q r s) (S Q r s) (f Q r s)
          (Dp*b) (Dp*b^2) (η*b^2) (mul_nonneg η0 (sq_nonneg b)) (diag Q hQ r hr s hs (lt_of_not_ge size))
          (near Q hQ r hr s hs) (far Q hQ r hr s hs)
        change Hq Q r s (fun x => (∑v∈S Q r s,f Q r s v x)^2)≤
          (Dp*b)*cnt Q r s+(Dp*b^2)*nearCnt Q r s+(η*b^2)*(cnt Q r s)^2 at w
        have c0 : 0≤cnt Q r s := Nat.cast_nonneg _
        have n0 : 0≤nearCnt Q r s := Nat.cast_nonneg _
        have W0 : 0≤(Dp*b)*cnt Q r s+(Dp*b^2)*nearCnt Q r s+(η*b^2)*(cnt Q r s)^2 :=
          add_nonneg (add_nonneg (mul_nonneg (mul_nonneg d0 b0) c0) (mul_nonneg (mul_nonneg d0 (sq_nonneg b)) n0))
            (mul_nonneg (mul_nonneg η0 (sq_nonneg b)) (sq_nonneg (cnt Q r s)))
        have z := (mul_le_mul_of_nonneg_left w w0).trans (mul_le_mul_of_nonneg_right cap W0)
        linarith only [z])
  apply p.trans
  simp only [markedAdd,markedScale]
  have a := markedConst q (M N) plenty.2.2.1 (by norm_num : (0:ℝ)≤3)
  have c := mul_le_mul_of_nonneg_left z.1 (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg d0 b0))
  change 3*(Dp*b)*markedMean q (M N) cnt≤3*(Dp*b)*(6*m) at c
  have near := mul_le_mul_of_nonneg_left z.2.2 (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg d0 (sq_nonneg b)))
  have far := mul_le_mul_of_nonneg_left z.2.1 (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg η0 (sq_nonneg b)))
  have pay := mul_le_mul_of_nonneg_right budget (sq_nonneg (m*b))
  change 3*(K₀*Dp/(ShortDescent.angleBins N:ℝ)+11*η)*(m*b)^2≤_ at pay
  change 3*(Dp*b^2)*markedMean q (M N) nearCnt≤3*(Dp*b^2)*(K₀*m^2/(ShortDescent.angleBins N:ℝ)) at near
  change _≤3*(η*b^2)*(11*m^2) at far
  have id : 3*(Dp*b^2)*(K₀*m^2/(ShortDescent.angleBins N:ℝ))+3*(η*b^2)*(11*m^2)=
      3*(K₀*Dp/(ShortDescent.angleBins N:ℝ)+11*η)*(m*b)^2 := by ring
  refine (add_le_add (add_le_add (add_le_add a c) near) far).trans ?_
  nlinarith only [id,pay]

end OriginalMainWeightedAggregate

#print axioms OriginalMainWeightedAggregate.rationalPrices
#print axioms OriginalMainWeightedAggregate.offDiagonal
#print axioms OriginalMainWeightedAggregate.singleton
#print axioms OriginalMainWeightedAggregate.conditionalSquare
#print axioms OriginalMainWeightedAggregate.originalSquare
