module

public import MainRoutedEarlyExcess
public import MainRoutedEarlyIncidence
public import MainRecursivePrice

@[expose] public section

/-! Astra 6.2. Apply the original marked source excess at the
actual child cap of each of the first three routed windows. -/
noncomputable section
namespace MainRoutedEarlyTree

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open MainRoutedEarlyIncidence MainRoutedEarlyExcess MainRoutedEarlyResidual
open MainActualRecursiveMass MainActualRecursiveTree
open MainReciprocalChildSum (ChildPrime childPrimes childData)
open FifthIncomingAllPrimes (Incoming incomingPrimes)
open FifthHighBoxes (nextBits)
open FifthIncomingNormalization (M y)
open OriginalMainLocalCount (BaseFamily fieldForm fieldForm_at)
open OriginalSignedRootTape (finiteMass)
open scoped Classical Topology BigOperators

set_option maxRecDepth 13000
set_option maxHeartbeats 10000000

def childStep (N : ℕ) (j : Fin 5) := nextBits N (levelBits N (route j))

abbrev Child (N : ℕ) (j : Fin 5) := ChildPrime N (levelBits N (route j)) (61/50)

def errorScale (N : ℕ) :=
  sqrt ((2*(240+3*closePrice)+6)*(D N)^(-7*B N))*
    (AuxiliaryOuterBand.factor 1*(D N)^(130:ℝ))

theorem budget : ∀ᶠ N : ℕ in atTop,
    (D N)^(17131:ℝ)*(D N)^(-3*B N)+2*errorScale N*(D N)^(3:ℝ)≤
      (D N)^(-(11/4:ℝ)*B N) := by
  let C := sqrt (2*(240+3*closePrice)+6)*AuxiliaryOuterBand.factor 1
  filter_upwards [geometry,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 100000,
    Dtop.eventually_ge_atTop (max 2 (2*C))] with N g hB dC
  have d1 := g.1
  have dp := zero_lt_one.trans_le d1
  have c0 : 0≤2*(240+3*closePrice)+6 := by unfold closePrice; norm_num
  have es : errorScale N=C*(D N)^(130-7*B N/2) := by
    unfold errorScale
    rw [sqrt_mul c0,sqrt_eq_rpow ((D N)^(-7*B N)),←rpow_mul dp.le]
    dsimp only [C]
    rw [show 130-7*B N/2= -7*B N*(1/2)+130 by ring,rpow_add dp]
    ring
  let t : ℝ := -(11/4:ℝ)*B N-1
  have a : (D N)^(17131:ℝ)*(D N)^(-3*B N)≤(D N)^t := by
    rw [←rpow_add dp]
    exact rpow_le_rpow_of_exponent_le d1 (by dsimp only [t];linarith only [hB])
  have b : 2*errorScale N*(D N)^(3:ℝ)≤(D N)^t := by
    rw [es,show 2*(C*(D N)^(130-7*B N/2))*(D N)^(3:ℝ)=
      (2*C)*((D N)^(130-7*B N/2)*(D N)^(3:ℝ)) by ring,←rpow_add dp]
    apply (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans dC) (rpow_nonneg dp.le _)).trans
    nth_rw 1 [←rpow_one (D N)]
    rw [←rpow_add dp]
    exact rpow_le_rpow_of_exponent_le d1 (by dsimp only [t];linarith only [hB])
  calc
    _ ≤ (D N)^t+(D N)^t := add_le_add a b
    _ = 2*(D N)^t := by ring
    _ ≤ D N*(D N)^t := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans dC) (rpow_nonneg dp.le _)
    _ = _ := by
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add dp]
      congr 1
      dsimp only [t]
      ring

theorem recursive (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s →
       n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
       ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
       let u := originalSampler N large sp
       let bad := failedTree A N.size.size (childStep N j)
       originalLoss u (fun q : Child N j => q.val) (fun q=>bad q.val) N n j (lowEdge s) (fieldForm A)≤
         (D N)^(17131:ℝ)*(D N)^(-3*B N)+2*errorScale N*(D N)^(3:ℝ) := by
  filter_upwards [MainRoutedEarlyExcess.original rh grh,MainRoutedEarlyNormalization.actual rh,
    MainRoutedMarked.actualRootLikelihood,MainRoutedMarked.nonzeroRoute,
    MainRoutedMarked.rootCeilings,MainRoutedRational.actualGuards,
    MainRecursivePrice.cumulative rh grh,MainReciprocalChildSum.harmonicBudget,
    FifthIncomingAllPrimes.incomingRootGuard,FifthIncomingPooledBudget.parentDenominatorLower rh,
    geometry] with N excess weights root internal roots guards recursion harmonic incomingRoot lots geo
  intro j s n early band deg rough A large sp u bad
  let e := levelBits N (route j)
  let k := childStep N j
  let P := lowEdge s
  let f := fieldForm A
  let C := Child N j
  let S := childPrimes N e (61/50)
  letI : ∀q : C,Fact q.val.Prime := fun q => ⟨(childData q).1⟩
  obtain ⟨_,ehi,cut,etop⟩ := internal j early
  have klo : baseBits N≤k := by
    change baseBits N≤ShortDescent.proposed N e (61/50)
    rw [ShortDescent.proposed]
    exact le_max_left _ _
  have khi : k≤firstBits N := cut.trans ehi
  have qY (q : C) : q.val≤childCeiling N j := (childData q).2.2
  have toIncoming (q : C) : q.val∈incomingPrimes N := by
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(childData q).2.1,(qY q).trans (roots j)⟩,(childData q).1⟩
  let ico (q : C) : Incoming N := ⟨q.val,toIncoming q⟩
  let μ (q : C) := markedMean u (M N) f
    (fun Q r (t : ZMod q.val) xs => if bad q.val Q r t xs then (1:ℝ) else 0)
  have g := guards j s band
  obtain ⟨_,_,_,thresholds,_,_⟩ := weights j s 1 early band (by decide)
    (Nat.one_le_of_lt (Nat.pow_pos (by decide)))
  have perPoint := averaged (q:=fun q : C => q.val) u (fun q=>bad q.val) j g.tagAboveSmooth
    (fun Q hQ q => ((qY q).trans_lt g.childAboveTag).trans
      ((Nat.le_add_right P P).trans_lt (by
        have h := g.upperTag.trans_lt (fieldPrimeData hQ).2.1
        simpa only [two_mul] using h)))
    (fun q => (qY q).trans g.childUnderWidth)
    (fun q => rough q.val (childData q).1 ((qY q).trans
      (Nat.pow_le_pow_right (by decide) (cut.trans etop))))
    (fun p hp => (thresholds p hp).1.le) f (fun Q hQ r hr => by
      dsimp only [f]
      rw [fieldForm_at A hQ hr]
      exact (A Q hQ r hr).evaluation)
  have Dp : 0<D N := zero_lt_one.trans_le geo.1
  have Fc : 0<AuxiliaryOuterBand.factor 1 := (exp_pos _).trans_le (le_max_left _ _)
  have const0 : 0<2*(240+3*closePrice)+6 := by unfold closePrice;norm_num
  have errPos : 0<errorScale N := mul_pos
    (sqrt_pos.mpr (mul_pos const0 (rpow_pos_of_pos Dp _))) (mul_pos Fc (rpow_pos_of_pos Dp _))
  have atPrime (q : C) :
      incomingDebit (N:=N) u j P f (bad q.val)≤
        (D N)^(17131:ℝ)*(μ q/(q.val:ℝ))+
          2*errorScale N*(1/(q.val:ℝ)) := by
    let p := q.val
    let b := bad p
    let l := load (N:=N) (q:=p) j P f
    have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr (childData q).1.pos
    have p2 := (incomingRoot (ico q)).1
    have likelihood (Q : ℕ) (_ : Q∈fieldPrimes (M N)) (r : ℕ) (_ : r∈offsets (M N))
        (t : ZMod p) (ht : admissible p Q r t) :=
      root j n p Q r deg p2 (qY q) (f Q r) t ht
    have mass : markedMean u (M N) f (fun _ _ (_ : ZMod p) _ => 1)≤3 := by
      have m := rationalOnMarks large sp f (fun _ _ (_ : ZMod p) => 1) (fun _ _ _ => zero_le_one)
        (fun Q hQ r hr t ht =>
          ⟨(div_pos zero_lt_one (mul_pos (by norm_num) p0)).trans_le (likelihood Q hQ r hr t ht).1,
            (likelihood Q hQ r hr t ht).2⟩)
      exact m.trans ((mul_le_mul_of_nonneg_left (FifthChildRationalGrid.markedConst p (M N)
        lots.2.2.1 zero_le_one) (by norm_num : (0:ℝ)≤3)).trans_eq (mul_one _))
    have tail := excess j s n early band deg rough (ico q) (qY q) A large sp
      (fun _ _ _ _ _ _ => True)
    have bound : markedMean u (M N) f (fun Q r t xs => (max (l Q r t xs-(D N)^(17131:ℝ)/(p:ℝ)) 0)^2)≤
        (errorScale N/(p:ℝ))^2 := by
      have sq := sq_sqrt (mul_nonneg const0.le (rpow_nonneg Dp.le (-7*B N)))
      apply tail.trans_eq
      unfold errorScale
      simp only [div_pow,mul_pow,sq]
      ring
    have u := debitOfExcess u f l b ((D N)^(17131:ℝ)/(p:ℝ)) (errorScale N/(p:ℝ))
      (div_pos errPos p0) mass bound
    exact u.trans_eq (by dsimp only [p,b,μ];ring)
  have actualMass : (∑q : C,μ q/(q.val:ℝ))=total k u A bad := by
    change _=∑p∈S,label u A bad p
    calc
      _ = ∑q : C,label u A bad q.val := by
        apply sum_congr rfl
        intro q _
        have hp := (childData q).1
        simp only [label,dif_pos hp,MainPrintedDirectFailure.mass,μ,f]
      _ = _ := by
        rw [show (univ : Finset C)=S.attach from univ_eq_attach S,sum_attach]
  have totalBound := recursion n k deg klo khi rough A large sp
  have harmon : (∑q : C,(1:ℝ)/(q.val:ℝ))≤(D N)^(3:ℝ) := by
    have a := MainReciprocalChildSum.harmonic N e (61/50)
    have b := harmonic e (61/50) ehi cut
    have c := mul_nonneg (by norm_num : (0:ℝ)≤7)
      (add_nonneg zero_le_one (log_nonneg (Nat.one_le_cast.mpr
        (Nat.one_le_of_lt (Nat.pow_pos (by decide) : 0<(2^k:ℕ)))) ))
    change (∑q : C,(1:ℝ)/(q.val:ℝ))≤1+log ((2^k:ℕ):ℝ) at a
    change 8*(1+log ((2^k:ℕ):ℝ))≤(D N)^(3:ℝ) at b
    linarith only [a,b,c]
  have h := perPoint.trans (sum_le_sum (fun q _ => atPrime q))
  rw [sum_add_distrib,←mul_sum,←mul_sum,actualMass] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left totalBound (rpow_nonneg Dp.le _))
    (mul_le_mul_of_nonneg_left harmon (mul_nonneg (by norm_num) errPos.le)))

theorem boundedRecursive (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s →
       n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
       ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
       let u := originalSampler N large sp
       let bad := failedTree A N.size.size (childStep N j)
       originalLoss u (fun q : Child N j => q.val) (fun q=>bad q.val) N n j (lowEdge s) (fieldForm A)≤
         (D N)^(-(11/4:ℝ)*B N) := by
  filter_upwards [recursive rh grh,budget] with N tree h
  intro j s n early band deg rough A large sp
  exact (tree j s n early band deg rough A large sp).trans h

#print axioms MainRoutedEarlyTree.recursive
#print axioms MainRoutedEarlyTree.budget
#print axioms MainRoutedEarlyTree.boundedRecursive
end MainRoutedEarlyTree
