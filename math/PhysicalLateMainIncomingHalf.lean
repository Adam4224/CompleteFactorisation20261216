module

public import PhysicalLateMainIncomingMoments
public import PhysicalDeterministicHalf

@[expose] public section

/-! Astra 6.2. The normalized full incoming count concentrates around one genuine mean before and after setup on each late main source. -/
noncomputable section
namespace PhysicalLateMainIncomingHalf
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Bands)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainJointLaw
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open NativeLateMainProjection (scale)
open PhysicalLateMainObservation (observed)
open MainPrivateGenusLimit (Rough)
open NativeWeightedPooledCentre (primeBias)
open PhysicalLateCountArithmetic (exceeds)
open OriginalFieldLaw
open scoped Classical Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀i s,Bands N i s →
      ∀q : Incoming k N,q.val≤childCeiling k N i → ∀n,n+2=mainDegree N →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size) (env : 0<envSize (M N)),
      let P:=law k N (M N) (n+2) large env
      let R:=PhysicalRootedLaw.mark (q:=q.val) base.form
      let A:=accepted (N:=N) base.form
      let mass:=PhysicalRootedLaw.count P R (fun _=>1)
      let Z:=fun Q r (t : ZMod q.val) xs=>observed k N i s Q r t (base.form Q r) xs
      let X:=lift Z
      0<mass ∧ ∀mp : 0<mass,
        let J:=PhysicalRootedLaw.rooted P R mp
        let K:=conditioned J (fun z=>A z.1)
        let e:=8*PhysicalLateMainPrices.tailPrice*(D N)^(-7*B N)
        J.prob (fun z=>J.mean X/2< |X z-J.mean X|)≤e ∧ K.prob (fun z=>K.mean X/2< |X z-K.mean X|)≤2*e := by
  filter_upwards [PhysicalLateMainComplete.original late rh grh 1 zero_lt_one,
    PhysicalLateMainIncomingMoments.all late rh grh (1/100) (by norm_num),massBounds late rh,
    FifthOwnRationalPopulation.fieldAndWidthTop.1.eventually_ge_atTop 2000,geometry] with N tail moments marks big geo
  intro nz odd rough i s band q qc n dn B₂ irr mon bd base large env P R A mass Z X
  let c:=scale k N i s q.val
  let b:=fun z : Tape×ZMod q.val=>primeBias (M N) z.1.1.1
  let T:=fun Q r (t : ZMod q.val) xs=>exceeds (c/20) (Z Q r t xs-c*primeBias (M N) Q)
  let ν:=FifthIncomingPublic.markedMean (NativeLateMainRootTape.originalSampler k N large) (M N) base.form (q:=q.val)
  let m:=ν (fun _ _ _ _=>1)
  let η:=(D N)^(-7*B N)
  obtain ⟨cp,pos,fit⟩:=moments odd rough i s band q qc n dn irr mon bd base large env
  obtain ⟨_,ml,_,raw⟩:=tail rough i s band q qc n dn irr mon bd base large
  obtain ⟨_,saved,ret⟩:=marks odd rough n dn q base large env
  refine ⟨pos,?_⟩
  intro mp J K e
  have good (z : Tape×ZMod q.val) (hz : z∈J.support) : 1≤b z ∧ b z≤134/100:=by
    have hQ : z.1.1.1∈fieldPrimes (M N):=(mem_product.mp (mem_sigma.mp (mem_product.mp hz).1).1).1
    dsimp only [b,primeBias]
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    exact PhysicalSourceRationalCentre.bounds big hQ
  have e0 : 0≤PhysicalLateMainPrices.tailPrice:=by norm_num [PhysicalLateMainPrices.tailPrice,PhysicalLateMainPrices.C,MainRoutedEarlyResidual.closePrice]
  have weight:=mul_nonneg e0 (rpow_nonneg (zero_le_one.trans geo.1) (-7*B N))
  have raw' : ν T≤PhysicalLateMainPrices.tailPrice*η:=raw
  have rr : ν T/m≤e:=by
    apply (div_le_iff₀ ((by norm_num : (0:ℝ)<1/8).trans_le ml)).mpr
    have p:=mul_le_mul_of_nonneg_left ml weight
    dsimp only [e,η] at *
    linarith only [raw',p]
  have eq:=(normalized (k:=k) large env base.form T mp ((by norm_num : (0:ℝ)<1/16).trans_le saved)).1
  have use : J.mean (fun z=>exceeds (c/20) (X z-c*b z))≤e:=eq.le.trans rr
  exact PhysicalDeterministicHalf.both J (fun z=>A z.1) X b cp (ret mp).1 (fit mp).1.1 (fit mp).2.1 good use
end PhysicalLateMainIncomingHalf
#print axioms PhysicalLateMainIncomingHalf.original
