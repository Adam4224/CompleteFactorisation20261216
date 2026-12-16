module

public import LateMainSourceAllOctaves
public import MainPhysicalPrivateQuota

@[expose] public section

/-! Astra 6.2. Late private class supply on the very same field and
coefficient word used by the five source searches. -/
noncomputable section
namespace LatePrivateSourceCoverage
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open MainRoutedSchedule (Bands Tagged)
open MainRoutedRational (lowEdge)
open NativeLateMainJointLaw (Tape law accepted)
open NativeLateMainRootTape (originalSampler)
open FifthIncomingPublic (BaseFamily markedMean)
open MainPrivateGenusLimit (Rough)
open LateMainSourceFirstStep (Child)
open LateMainSourceCleanPoint (Bad fails)
open LateMainSourceCleanBand (fraction)
open PrivateWindowPopulations PrivateWindowMinimum
open KalaiClassLaw MainPrivateSharedDraw
open OriginalFieldLaw FiniteExpectation
open scoped Topology Classical BigOperators
set_option maxHeartbeats 8300000
set_option maxRecDepth 24000

def mask {k N n : ℕ} [NeZero N] (retained : Bool) (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : ∀i : Fin 5,Bad (fun q : Child k N i=>q.val))
    (z : Tape) : Mask N :=
  fun i p=>fails (fun q : Child k N i.1=>q.val) (bad i.1) retained k i.1 p z.1.1 z.1.2
    large (f z.1.1 z.1.2) z.2

theorem factorTag {k N n : ℕ} [NeZero N] (retained : Bool) (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : ∀i : Fin 5,Bad (fun q : Child k N i=>q.val))
    (z : Tape) {r : Reduced N} (x : r∈represented (mask retained large f bad z))
    {p : ℕ} (pp : p.Prime) (dvd : p∣r.a) :
    ∃i : Bin N,p∈sourcePrimes (lowEdge (expn i)) ∧
      ¬mask retained large f bad z i p ∧ ¬NumericalPrimeBands.bad p := by
  obtain ⟨data,prod⟩:=(mem_filter.mp x).2
  rw [prod] at dvd
  obtain ⟨q,hq,div⟩:=(pp.prime.dvd_finsetProd_iff id).mp dvd
  obtain ⟨i,_,h⟩:=mem_biUnion.mp hq
  have U : q∈usable (mask retained large f bad z) i := (mem_powersetCard.mp (data.2 i).property).1 h
  obtain ⟨tag,_,clean,num⟩:=mem_filter.mp U
  have qp := (sourcePrimeData tag).1
  have eq : p=q := ((Nat.dvd_prime qp).mp div).resolve_left pp.ne_one
  exact ⟨i,eq ▸ tag,eq ▸ clean,eq ▸ num⟩

private theorem fits {N K : ℕ} (np : 0<N) (hK : cap N≤2^K)
    (S : Finset (Reduced N)) (η : ℝ) (mass : exp (-((1077/1375+η)*H N))≤formMass hK S)
    (genus : (MainPrivateGenusLimit.squareMapCard N:ℝ)≤exp (η*H N)) :
    ¬MainPhysicalPrivateQuota.misses np hK S η := by
  letI := MainFivePrivateClasses.quadraticDomain np
  letI := finiteClasses np
  have size : (MainPrivateSharedClass.torsion (G N)).card=MainPrivateGenusLimit.squareMapCard N := by
    rw [MainPrivateGenusLimit.squareMapCard_eq np,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun x : G N=>x^2=1)).symm
  have torPos : (0:ℝ)<MainPrivateGenusLimit.squareMapCard N :=
    Nat.cast_pos.mpr (MainPrivateGenusLimit.squareMapCard_positive np)
  have gp : exp (-(η*H N))≤1/((MainPrivateSharedClass.torsion (G N)).card:ℝ) := by
    rw [size,exp_neg,←one_div]
    exact one_div_le_one_div_of_le torPos genus
  obtain ⟨a,b⟩:=joint np hK S
  intro fail
  rcases fail with small|⟨I,good,small⟩
  · exact not_lt_of_ge (gp.trans a) small
  · exact not_lt_of_ge (mass.trans (b I good)) small

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (η : ℝ) (η0 : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(np : 0<N),∀[NeZero N],Odd N → Rough N →
    ∀(n : ℕ),n+2=mainDegree N → ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (env : 0<envSize (M N)),
    let f:=base.form
    let P:=law k N (M N) (n+2) large env
    let A:=accepted (N:=N) f
    let K:=conditioned P A
    ∀bad : ∀i : Fin 5,Bad (fun q : Child k N i=>q.val),
      (∀i : Fin 5,
        (∑q : Child k N i,markedMean (originalSampler k N large) (M N) f
          (fun Q r t xs=>if bad i q Q r t xs then 1 else 0)/(q.val:ℝ))≤(D N)^(-3*B N)) →
      let absent:=fun a z=>MainPhysicalPrivateQuota.misses np (KalaiOuterAcceptance.scale_covers N)
        (represented (mask a large f bad z)) η
      P.prob (absent false)≤(D N)^(-2*B N) ∧ K.prob (absent true)≤(D N)^(-2*B N) := by
  filter_upwards [LateMainSourceAllOctaves.actual late rh grh,MainTopUsableSplit.allBands rh grh,
    MainRoutedTopNormalization.bandTags,PrivateWindowMinimum.covered,MainFivePhysicalMass.finite,
    MainPrivateScreenPrice.relative,MainPrivateEntropyCost.coefficient η η0,
    MainPrivateGenusLimit.eventualCap η0,MainRoutedSchedule.smallTime]
    with N octaves supply tags count finite relative cost genus top
  intro np nz odd rough n deg G irr mon bd base large env f P A K bad mass absent
  let hK:=KalaiOuterAcceptance.scale_covers N
  letI := MainFivePrivateClasses.quadraticDomain np
  let scarce:=fun a (z : Tape)=>∃b∈LateMainSourceAllOctaves.octaves N,1/4<fraction a b.1 b.2 large f (bad b.1) z
  have m (a : Bool) (z : Tape) (full : ¬scarce a z) :
      choices (@capacity N)≤(represented (mask a large f bad z)).card := by
    apply count
    intro i
    have hi : Bands N i.1 (expn i) := i.2.property
    have ci : (⟨i.1,expn i⟩ : Σ _ : Fin 5,ℕ)∈LateMainSourceAllOctaves.octaves N :=
      LateMainSourceAllOctaves.member.mpr hi
    have cp : 0<((sourcePrimes (lowEdge (expn i))).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (tags i.1 (expn i) hi).1)
    have raw := le_of_not_gt (fun f=>full ⟨_,ci,f⟩)
    change (((sourcePrimes (lowEdge (expn i))).filter (mask a large f bad z i)).card:ℝ)/
      ((sourcePrimes (lowEdge (expn i))).card:ℝ)≤1/4 at raw
    have h := (div_le_iff₀ cp).mp raw
    exact supply i.1 (expn i) hi odd _ (by linarith only [h])
  have largeT : 0<topBits N := by have :=top.1; omega
  have denPos : 0<MainFivePhysicalMass.denominator N := prod_pos (fun j _=>
    Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.mul_pos (by decide : 0<64) largeT))))
  have clsPos : (0:ℝ)<Fintype.card (Reduced N) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_reduced np))
  have cpos : 0<(MainPrivateScreenPrice.cost N:ℝ) := by
    have sz:0<N.size.size:=Nat.size_pos.mpr (Nat.size_pos.mpr np)
    have each (j : Fin 5) : 0<MainPrivateScreenPrice.window N j :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.factorial_pos _)
        (Nat.pow_pos (Nat.mul_pos (by decide : 0<16384) (Nat.pow_pos sz))))
    exact Nat.cast_pos.mpr (Nat.mul_pos (by positivity) (prod_pos (fun j _=>each j)))
  have castD : (0:ℝ)<MainFivePhysicalMass.denominator N := Nat.cast_pos.mpr denPos
  have bound (a : Bool) (z : Tape) (full : ¬scarce a z) :
      exp (-((1077/1375+η)*H N))≤formMass hK (represented (mask a large f bad z)) := by
    let S:=represented (mask a large f bad z)
    have prod : (MainFivePhysicalMass.numerator N:ℝ)≤(MainFivePhysicalMass.denominator N:ℝ)*S.card := by
      exact_mod_cast finite.trans (Nat.mul_le_mul_left _ (m a z full))
    have reciprocal : 1/(MainPrivateScreenPrice.cost N:ℝ)≤
        (MainFivePhysicalMass.numerator N:ℝ)/((MainFivePhysicalMass.denominator N:ℝ)*Fintype.card (Reduced N)) := by
      apply (div_le_div_iff₀ cpos (mul_pos castD clsPos)).mpr
      rw [one_mul]
      exact_mod_cast relative
    have mS : (MainFivePhysicalMass.numerator N:ℝ)/((MainFivePhysicalMass.denominator N:ℝ)*Fintype.card (Reduced N))≤
        formMass hK S := by
      rw [exactMass np,←div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ castD).mpr (by simpa only [mul_comm] using prod)) clsPos.le
    have cap := (log_le_iff_le_exp cpos).mp cost
    rw [exp_neg,←one_div]
    exact (one_div_le_one_div_of_le cpos cap).trans (reciprocal.trans mS)
  have short (a : Bool) (z : Tape) (badNorm : absent a z) : scarce a z := by
    by_contra clean
    exact (fits np hK _ η (bound a z clean) (genus rough)) badNorm
  obtain ⟨x,y⟩:=octaves odd rough n deg irr mon bd base large env bad mass
  exact ⟨(P.prob_mono (fun z _=>short false z)).trans x,
    (K.prob_mono (fun z _=>short true z)).trans y⟩

end LatePrivateSourceCoverage
set_option linter.hashCommand false in
#print axioms LatePrivateSourceCoverage.actual
