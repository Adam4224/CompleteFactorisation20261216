module

public import PhysicalAuxiliaryCountLaw
public import NativeEmptyCrtGuard
public import PhysicalRationalNonunit
public import MainRoutedOwnTail

@[expose] public section

/-! Astra 6.2. Original unmarked main field setup, including exhausted
coefficient tapes and nonunit rational denominators. -/
noncomputable section
namespace PhysicalUnmarkedMainGuard
open Filter Real Finset IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open FifthIncomingPublic PhysicalAcceptedMoments OriginalFiniteCoefficientLaw
open PhysicalFiniteSampler PhysicalAuxiliaryCountLaw FifthWindowCase
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem fibre (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀{n M Q r : ℕ},n+2=mainDegree N → ∀{F : Polynomial (ZMod 2)} (base : BaseFamily N n M F),
    Q∈fieldPrimes M → r∈offsets M → IsUnit (Q:ZMod N) → ∀(sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size),
    let P:=vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
    1-P.prob (accept (N:=N) Q r (base.form Q r))≤2*exp (-(K*H N)) := by
  filter_upwards [PhysicalCrtGuardTransfer.main (ι:=Fin 0) K kp,OriginalSignedRootTape.precisionRate K kp.le,
    FifthOwnSeparated.coefficientPrices,geometry,timeTop.eventually_gt_atTop 0] with N guard precision size geo hp
  intro neN odd rough n M Q r dn F base hQ hr unit sp jp P
  let g:=emptySystem (n+2)
  let S:=accepts id g.event
  let A:=accept (N:=N) Q r (base.form Q r)
  let σ:=ShortScorePhysicalWidth.sigma N
  have ic : g.index≤PhysicalRootIndexRoom.cap N:=by
    have idx : g.index=1:=by simp [g,CompatibleFiniteRoots.System.index]
    rw [idx]
    exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have conditional:=guard odd rough dn base hQ hr unit g (fun i=>Fin.elim0 i) ic sp jp
  have aj:=NativeEmptyCrtGuard.removeCondition P S A
  change 1-P.prob A≤1-P.prob S+(1-(rootLaw g σ N.size sp jp).prob A) at aj
  have eq : P.prob S=FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun _=>1):=by
    dsimp only [S,P,g]
    rw [emptyEvent,PhysicalMarkedGuardMeasure.mass]
    simp only [OriginalSignedRootTape.finiteMass,Set.indicator_univ,FifthOwnFieldCount.finiteMean,σ]
  have dim : n+2≤N.size:=by rw [dn];exact (Nat.le_mul_of_pos_left _ (by decide : 0<8)).trans size.2.1
  have ex:=FifthOwnFieldCount.exhaustionBound σ N.size (n+2) size.1 sp dim
  let δ:=exp (-(K*H N))
  have δ0 := exp_pos (-(K*H N))
  have d1 : δ≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg kp.le hp.le))
  have pr:=precision 1 (by decide) (Nat.pow_pos (by decide)) δ (by simp only [δ,neg_mul,le_refl])
  have B0 : 0≤B N:=by unfold B;positivity
  have rate : (D N)^(-8*B N)≤1:=rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [B0])
  have ss : δ^2≤δ:=by rw [pow_two];exact mul_le_of_le_one_left δ0.le d1
  have pay : 2*exp (-(N.size:ℝ)^10)≤δ:=by
    have a:=mul_le_of_le_one_right (sq_nonneg δ) rate
    simp only [Nat.cast_one,mul_one] at pr
    linarith only [pr,a,ss,(exp_pos (-(N.size:ℝ)^10))]
  rw [eq] at aj
  exact aj.trans ((add_le_add (ex.trans pay) conditional).trans_eq (by ring))

theorem original (rh : RiemannHypothesis) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀{n : ℕ},n+2=mainDegree N → ∀{F : Polynomial (ZMod 2)} (base : BaseFamily N n (fieldHeight N) F),
    ∀(sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size),
    let P:=vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
    let A:=fun Q r=>accept (N:=N) Q r (base.form Q r)
    1-originalMean (fieldHeight N) (fun Q r=>P.prob (A Q r))≤3*exp (-(K*H N)) := by
  filter_upwards [fibre K kp,PhysicalRationalNonunit.original rh K kp,FifthIncomingPooledBudget.parentDenominatorLower rh] with N cell rational env
  intro neN odd rough n dn F base sp jp P A
  let M:=fieldHeight N
  let δ:=exp (-(K*H N))
  let b:=fun (Q : ℕ)=>if IsUnit (Q:ZMod N) then (0:ℝ) else 1
  have h:=originalMono M (fun Q r=>1-P.prob (A Q r)) (fun Q _=>b Q+2*δ) (fun Q hQ r hr=>by
    by_cases unit : IsUnit (Q:ZMod N)
    · simpa only [b,if_pos unit,zero_add] using cell odd rough dn base hQ hr unit sp jp
    · simp only [b,if_neg unit]
      have p0 : 0≤P.prob (A Q r):=P.mean_nonneg (fun _ _=>by split <;> norm_num)
      linarith only [p0,(exp_pos (-(K*H N)))])
  have pos : 0<envSize M:=env.2.2.1
  have id : originalMean M (fun Q r=>1-P.prob (A Q r))=1-originalMean M (fun Q r=>P.prob (A Q r)) := calc
    _ = originalMean M (fun _ _=>1)-originalMean M (fun Q r=>P.prob (A Q r)):=by simp only [originalMean,sum_sub_distrib,sub_div]
    _ = _:=by rw [meanConst M pos]
  rw [id,meanAdd,meanConst M pos] at h
  have r0 : originalMean M (fun Q _=>b Q)≤δ:=by
    refine le_trans ?_ rational
    apply originalMono
    intro Q _ r _
    by_cases hQ : IsUnit (Q:ZMod N)
    · simp only [b,if_pos hQ,le_refl]
    · simp only [b,if_neg hQ,le_refl]
  exact h.trans ((add_le_add_left r0 (2*δ)).trans_eq (by ring))

end PhysicalUnmarkedMainGuard
#print axioms PhysicalUnmarkedMainGuard.original
