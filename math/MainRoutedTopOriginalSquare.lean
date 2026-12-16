module

public import MainRoutedTopResidual
public import MainRoutedEarlyPopulation

@[expose] public section

/-! Astra 6.2. Integrate both upper source windows on the original
root-marked law, including exceptional rational environments. -/
noncomputable section
namespace MainRoutedTopOriginalSquare
open Real Filter Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation MainRoutedSchedule MainRoutedRational FifthIncomingNormalization
open FifthIncomingAllPrimes (Incoming incomingData)
open MainRoutedTopResidual (nearPrice residual)
open MainRoutedEarlyResidual (closePrice)
open OriginalSignedRootTape
open FifthChildRationalGrid (markedMean markedMono markedScale markedAdd)
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

theorem integrated (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (b n : ℕ), route j=0 → Bands N j b → n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀q : Incoming N,∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 →
      ∀(base : FifthIncomingPublic.BaseFamily N n (M N) G) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
      let P := lowEdge b
      let f := base.form
      let m := pool N q.val P
      let c := incomingDensity N q.val
      FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp) (M N) f
        (fun Q r (s : ZMod q.val) xs =>
          (∑v∈sourcePoints q.val (y N) (M N) (V N) P Q r s,
            residual N q.val Q r (f Q r) v (PhysicalFiniteSampler.decode (n+2) xs))^2) ≤
        81*m+3*(nearPrice N*c^2)*(closePrice*m^2/(mesh N:ℝ))+
          156*exp (-(76*ShortDescent.rate N))*(m*c)^2 := by
  filter_upwards [MainRoutedTopResidual.conditional rh grh,MainRoutedEarlyPopulation.rationalMomentsAll rh grh,
    MainRoutedPoolPrices.gridAll rh grh,MainRoutedTopOwn.topGeometry] with N localSquare moments grid geom
  intro j b n top band deg rough q G mon irr gd base large sp P f m c
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let S := fun Q r s=>sourcePoints q.val (y N) (M N) (V N) P Q r s
  let E := fun Q r (s : ZMod q.val)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let R := fun Q r (s : ZMod q.val) (x : Fin (n+2)→ℤ)=>(∑v∈S Q r s,residual N q.val Q r (f Q r) v x)^2
  let W := fun Q r s=>(q.val:ℝ)*finiteMass N.size (ShortScorePhysicalWidth.sigma N) (E Q r s)
  let cnt := fun Q r (s : ZMod q.val)=>(sourceCount q.val (y N) (M N) (V N) P Q r s:ℝ)
  let close := fun Q r (s : ZMod q.val)=>((FifthChildSlopeGrid.pairSet (mesh N) (S Q r s)).card:ℝ)
  let A := nearPrice N*c^2
  let U := exp (-(76*ShortDescent.rate N))*c^2
  have posA : 0≤A := by dsimp only [A,nearPrice];positivity
  have posU : 0≤U := mul_nonneg (exp_pos _).le (sq_nonneg _)
  have localAt (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) (t : ZMod q.val)
      (ht : admissible q.val Q r t) :=
    localSquare j b n top band deg rough q G mon irr gd base large sp Q hQ r hr t ht
  have contact (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) (t : ZMod q.val)
      (ht : admissible q.val Q r t) : 0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) (E Q r t) :=
    (localAt Q hQ r hr t ht).1
  change FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp) (M N) f
    (fun Q r s xs=>R Q r s (PhysicalFiniteSampler.decode (n+2) xs))≤_
  rw [OriginalMainCountAtPrintedStep.publicTape large sp f R,←OriginalMainLocalCount.sameTape E R contact]
  have entry := markedMono q.val (M N)
    (fun Q r t=>W Q r t*finiteMean N.size (ShortScorePhysicalWidth.sigma N) (E Q r t) (R Q r t))
    (fun Q r t=>3*cnt Q r t+(3*A)*close Q r t+(3*U)*(cnt Q r t)^2) (fun Q hQ r hr t ht=>by
      have l:=localAt Q hQ r hr t ht
      have wn : 0≤W Q r t := mul_nonneg (Nat.cast_nonneg _) l.1.le
      have bound : 0≤cnt Q r t+A*close Q r t+U*(cnt Q r t)^2 :=
        add_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg posA (Nat.cast_nonneg _))) (mul_nonneg posU (sq_nonneg _))
      have compare:=mul_le_mul l.2.2 l.2.1 wn bound
      change W Q r t*finiteMean N.size (ShortScorePhysicalWidth.sigma N) (E Q r t) (R Q r t)≤_
      rw [mul_comm (W Q r t)]
      apply compare.trans_eq
      change (cnt Q r t+A*close Q r t+U*(cnt Q r t)^2)*3=_
      ring)
  obtain ⟨vGeom,yGeom⟩:=geom j top
  have cap : q.val≤childCeiling N j := yGeom.symm ▸ (incomingData q).2.2
  obtain ⟨one,two,_⟩:=moments j b band q cap
  have closeBound:=(grid j b band q cap).2
  rw [vGeom] at one two closeBound
  rw [markedAdd,markedAdd,markedScale,markedScale,markedScale] at entry
  have a : markedMean q.val (M N) cnt≤27*m := one
  have b : markedMean q.val (M N) close≤closePrice*m^2/(mesh N:ℝ) := closeBound
  have d : markedMean q.val (M N) (fun Q r t=>(cnt Q r t)^2)≤52*m^2 := two
  have paid:=entry.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤3))
    (mul_le_mul_of_nonneg_left b (mul_nonneg (by norm_num) posA))) (mul_le_mul_of_nonneg_left d (mul_nonneg (by norm_num) posU)))
  exact paid.trans_eq (by dsimp only [U,A];ring)
end MainRoutedTopOriginalSquare
#print axioms MainRoutedTopOriginalSquare.integrated
