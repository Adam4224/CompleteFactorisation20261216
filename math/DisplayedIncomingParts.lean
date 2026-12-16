module

public import PrintedIncomingObserved
public import NativeMainTopProxyTight

@[expose] public section

/-! Astra 6.2. One native signed decomposition across all five printed
complete marked octaves, with separate bounds on its two error tests. -/
noncomputable section
namespace DisplayedIncomingParts
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational
open FifthIncomingAllPrimes (Incoming incomingData)
open NativeMainIncomingUnifiedData (scale adapt checkedForm sameSupport upper)
open FifthIncomingPublic (BaseFamily markedMean originalSampler scaleOnMarks)
open NativeRoutedNarrow (proxyFail)
open MainPrivateGenusLimit (Rough)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 11000000
set_option maxRecDepth 23000
local instance {N : ℕ} (q : Incoming N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def sites {q : ℕ} (N : ℕ) (j : Fin 5) (s Q r : ℕ) (t : ZMod q) :=
  if j.val<3 then NativeMainEarlyIncomingProxy.siteSum N j s q Q r t
    else NativeMainTopIncomingProxy.siteSum N q (lowEdge s) Q r t

def proxy {q n : ℕ} (N : ℕ) (j : Fin 5) (s Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ) :=
  if j.val<3 then NativeMainEarlyIncomingProxy.proxySum N j s q Q r t f x
    else NativeMainTopIncomingProxy.proxySum N q (lowEdge s) Q r t f x

def signed {q n : ℕ} (N : ℕ) (j : Fin 5) (s Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ) :=
  if j.val<3 then NativeMainEarlyIncomingCount.signedSum N j s q Q r t f x
    else NativeMainTopIncomingCount.signedSum N q (lowEdge s) Q r t f x

theorem range {q n : ℕ} [Fact q.Prime] (N : ℕ) (j : Fin 5) (s Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    let Z:=PrintedIncomingObserved.count N j s Q r t f xs
    0≤Z ∧ Z≤(NativeMainEarlyIncomingProxy.points N j s q Q r t).card := by
  intro Z
  dsimp only [Z,PrintedIncomingObserved.count]
  by_cases u : IsUnit (Q:ZMod N)
  · rw [if_pos u,NativeMainEarlyIncomingCount.count,dif_neg (NeZero.ne q)]
    refine ⟨sum_nonneg (fun v _=> (sourcePointUnit f t v xs).1),?_⟩
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s:=NativeMainEarlyIncomingProxy.points N j s q Q r t) (fun v _=>(sourcePointUnit f t v xs).2))
  · rw [if_neg u]
    exact ⟨le_rfl,Nat.cast_nonneg _⟩

theorem parts :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s →
      ∀(n q Q r : ℕ) [Fact q.Prime],Q∈fieldPrimes (M N) → r∈offsets (M N) →
      IsUnit (Q:ZMod N) → ∀(t : ZMod q) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)),
      xs.length=n+2 → FifthIncomingPublic.marked Q r f t xs →
      let x:=PhysicalFiniteSampler.decode (n+2) xs
      PrintedIncomingObserved.count N j s Q r t f xs=proxy N j s Q r t f x+signed N j s Q r t f x := by
  filter_upwards [actualGuards,MainRoutedTopOwn.topGeometry] with N guards top
  intro j s band n q Q r prime hQ hr qu t f xs len yes x
  change (if IsUnit (Q:ZMod N) then NativeMainEarlyIncomingCount.count N j s q Q r t f xs else 0)=_
  rw [if_pos qu]
  have yp := (guards j s band).tagAboveSmooth
  by_cases early : j.val<3
  · simp only [proxy,signed,if_pos early]
    exact NativeMainEarlyIncomingCount.countOnMark j s t f xs len yes yp hQ hr
  · simp only [proxy,signed,if_neg early]
    obtain ⟨w,c⟩ := top j (upper early)
    exact NativeMainTopIncomingCount.countOnMark j s t f xs len yes yp hQ hr w c

def signedCharge : ℝ :=
  max ((240+3*MainRoutedEarlyResidual.closePrice)/NativeMainIncomingWeights.lowerWeight^2)
    (1/NativeMainTopDenominator.lowerWeight^2)

private theorem normalize {E C m c a : ℝ} (mp : 0<m) (ap : 0<a) (lc : a*m≤c)
    (n0 : 0≤C) (raw : E≤C*m^2) : (1/c^2)*E≤C/a^2 := by
  have cp : 0<c := (mul_pos ap mp).trans_le lc
  have m0 : 0≤m/c := div_nonneg mp.le cp.le
  have mC : m/c≤1/a := (div_le_div_iff₀ cp ap).mpr (by simpa only [mul_comm,one_mul,mul_one] using lc)
  have square := pow_le_pow_left₀ m0 mC 2
  calc
    _ ≤ (1/c^2)*(C*m^2) := mul_le_mul_of_nonneg_left raw (one_div_nonneg.mpr (sq_nonneg _))
    _ = C*(m/c)^2 := by rw [div_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left square n0).trans_eq (by rw [div_pow,one_pow]; ring)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),Bands N j s → n+2=mainDegree N → Rough N →
      ∀q : Incoming N,q.val≤childCeiling N j → ∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 →
      ∀A : BaseFamily N n (M N) G,∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let f := A.form
      let ν := markedMean (originalSampler N large sp) (M N) f (q:=q.val)
      let c := scale N j s q.val
      let S := sites N j s (q:=q.val)
      let U := fun Q r t xs=>proxy N j s Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
      let R := fun Q r t xs=>signed N j s Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
      ν (fun Q r t xs=>proxyFail (S Q r t) (U Q r t xs))≤6*(D N)^(-7*B N) ∧
      ν (fun Q r t xs=>(R Q r t xs/c)^2)≤signedCharge*(D N)^(-7*B N) := by
  filter_upwards [MainRoutedEarlyResidual.integrated rh grh,NativeMainEarlyIncomingProxy.original rh grh,
    NativeMainEarlyIncomingCount.scaleLowerActual rh grh,
    MainRoutedTopOriginalSquare.integrated rh grh,MainRoutedTopOriginalPrice.prices rh,
    NativeMainTopIncomingProxy.stretched 1 zero_lt_one,NativeMainTopProxyTight.original rh,NativeMainTopIncomingCount.positivity rh,
    IntegerInputScales.geometry] with N early earlyP earlyScale top topPrice small topP topScale geom
  intro j s n band dn rough q qc G mon irr fd A large sp f ν c S U R
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let u:=originalSampler N large sp
  let η:=(D N)^(-7*B N)
  have e0 : 0≤η := rpow_nonneg (zero_le_one.trans geom.1) _
  have move (c : ℝ) (F : ℕ→ℕ→ZMod q.val→List (Option ℤ)→ℝ) :
      ν (fun Q r t xs=>(F Q r t xs/c)^2)=(1/c^2)*ν (fun Q r t xs=>(F Q r t xs)^2) := by
    have h (x : ℝ) : (x/c)^2=(1/c^2)*x^2 := by rw [div_pow];ring
    simp_rw [h]
    exact scaleOnMarks u (M N) f _ _
  by_cases e : j.val<3
  · let A' := adapt dn A mon irr fd
    let f' := OriginalMainLocalCount.fieldForm A'
    have h (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) : f' Q r=f Q r :=
      checkedForm dn A mon irr fd hQ hr
    have p := earlyP j s n e band dn q qc A' large sp
    have a := early j s n e band dn rough q qc A' large sp
    let Fe := fun Q r (t : ZMod q.val) xs=>
      NativeMainEarlyIncomingCount.signedSum N j s q.val Q r t (f' Q r) (PhysicalFiniteSampler.decode (n+2) xs)
    have eq : markedMean u (M N) f' (fun Q r t xs=>(Fe Q r t xs)^2)=
        ν (fun Q r t xs=>(R Q r t xs)^2) :=
      sameSupport u f' f _ _ h (fun Q hQ r hr _ _=>by simp only [Fe,R,signed,if_pos e,h Q hQ r hr])
    have eqp : markedMean u (M N) f' (fun Q r t xs=>NativeMainEarlyIncomingProxy.fails
        (NativeMainEarlyIncomingProxy.siteSum N j s q.val Q r t)
        (NativeMainEarlyIncomingProxy.proxySum N j s q.val Q r t (f' Q r) (PhysicalFiniteSampler.decode (n+2) xs)))=
        ν (fun Q r t xs=>proxyFail (S Q r t) (U Q r t xs)) :=
      sameSupport u f' f _ _ h (fun Q hQ r hr _ _=>by
        simp only [S,U,sites,proxy,if_pos e,h Q hQ r hr,NativeMainEarlyIncomingProxy.fails,proxyFail])
    refine ⟨eqp ▸ p,?_⟩
    let m:=sourceReference q.val (y N) (M N) (sourceWidth N j) (lowEdge s)*MainRoutedEarlyResidual.capDensity N j q.val
    obtain ⟨mp,lc⟩ := earlyScale j s e band q qc
    have lc' : NativeMainIncomingWeights.lowerWeight*m≤c := by
      rw [show c=NativeMainEarlyIncomingCount.scale N j s q.val from if_pos e]
      exact lc
    have rd : ν (fun Q r t xs=>(R Q r t xs)^2)≤((240+3*MainRoutedEarlyResidual.closePrice)*η)*m^2 := eq ▸ a
    have g0 : 0≤(240+3*MainRoutedEarlyResidual.closePrice)*η :=
      mul_nonneg (by norm_num [MainRoutedEarlyResidual.closePrice]) e0
    rw [move]
    have norm := normalize mp NativeMainEarlyIncomingCount.weightPos lc' g0 rd
    have z : (240+3*MainRoutedEarlyResidual.closePrice)*η/NativeMainIncomingWeights.lowerWeight^2=
        ((240+3*MainRoutedEarlyResidual.closePrice)/NativeMainIncomingWeights.lowerWeight^2)*η := by ring
    exact norm.trans (z.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) e0))
  · have et := upper e
    have p := topP j s n et band dn q G A large sp
    have eq : (fun Q r (t : ZMod q.val) xs=>proxyFail (S Q r t) (U Q r t xs))=
        fun Q r t xs=>proxyFail (NativeMainTopIncomingProxy.siteSum N q.val (lowEdge s) Q r t)
          (NativeMainTopIncomingProxy.proxySum N q.val (lowEdge s) Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)) := by
      funext Q r t xs
      simp only [S,U,sites,proxy,if_neg e]
    refine ⟨eq.symm ▸ p.trans (mul_le_mul_of_nonneg_right (by norm_num) e0),?_⟩
    let m:=sourceReference q.val (y N) (M N) (V N) (lowEdge s)*NativeMainTopDenominator.cap N q.val
    obtain ⟨mp,lc⟩ := topScale j s et band q
    have lc' : NativeMainTopDenominator.lowerWeight*m≤c := by
      rw [show c=NativeMainTopIncomingCount.scale N q.val (lowEdge s) from if_neg e]
      exact lc
    have a := (top j s n et band dn rough q G mon irr fd A large sp).trans (topPrice j s et band q)
    have debt : exp (-(70*ShortDescent.rate N))≤η := by
      have R0 : 0≤ShortDescent.rate N := rpow_nonneg (zero_le_one.trans geom.1) _
      have h : exp (-(70*ShortDescent.rate N))≤exp (-(69*ShortDescent.rate N)) :=
        exp_le_exp.mpr (by linarith only [R0])
      exact h.trans (by simpa only [one_mul] using small)
    have rd : ν (fun Q r t xs=>(R Q r t xs)^2)≤η*m^2 := by
      simp only [R,signed,if_neg e]
      exact a.trans (mul_le_mul_of_nonneg_right debt (sq_nonneg _))
    rw [move]
    have norm := normalize mp NativeMainTopDenominator.weightPos lc' e0 rd
    have z : η/NativeMainTopDenominator.lowerWeight^2=(1/NativeMainTopDenominator.lowerWeight^2)*η := by ring
    exact norm.trans (z.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) e0))

end DisplayedIncomingParts
#print axioms DisplayedIncomingParts.original
