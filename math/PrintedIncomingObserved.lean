module

public import NativeMainIncomingAllFive
public import PrintedMainOriginalCountLimit
public import PhysicalLateAuxiliaryErrors

@[expose] public section

/-! Astra 6.2. Assign zero to the terminal field-prime branch of each complete displayed incoming octave. -/
noncomputable section
namespace PrintedIncomingObserved
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule (Bands childCeiling)
open FifthIncomingNormalization (M)
open FifthIncomingAllPrimes (Incoming incomingData incomingRootGuard)
open NativeWeightedPooledCentre (primeBias)
open NativeMainIncomingUnifiedData (scale)
open NativeRoutedNarrow (fail)
open FifthIncomingPublic (BaseFamily markedMean originalSampler orderedOnMarks addOnMarks scaleOnMarks)
open scoped Classical Topology BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
local instance {N : ℕ} (q : Incoming N) : NeZero q.val:=⟨(incomingData q).1.ne_zero⟩

def count {n q : ℕ} (N : ℕ) (j : Fin 5) (s Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ:=
  if IsUnit (Q:ZMod N) then NativeMainEarlyIncomingCount.count N j s q Q r t f xs else 0

def bad (N Q : ℕ) : ℝ:=if IsUnit (Q:ZMod N) then 0 else 1

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),Bands N j s → n+2=mainDegree N →
      MainPrivateGenusLimit.Rough N → ∀q : Incoming N,q.val≤childCeiling N j →
      ∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 → ∀base : BaseFamily N n (M N) G,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let f:=base.form
      let u:=originalSampler N large sp
      let ν:=markedMean u (M N) f (q:=q.val)
      let mass:=ν (fun _ _ _ _=>1)
      let c:=scale N j s q.val
      let Z:=fun Q r (t : ZMod q.val) xs=>count N j s Q r t (f Q r) xs
      0<c ∧ (1:ℝ)/8≤mass ∧ ν (fun Q r t xs=>(Z Q r t xs-c*primeBias (M N) Q)^2)/(mass*c^2)≤ε ∧
      ν (fun Q r t xs=>fail c (Z Q r t xs-c*primeBias (M N) Q))≤
        (NativeMainIncomingAllFive.C+6)*(D N)^(-7*B N):=by
  obtain ⟨_,decay,_⟩:=PhysicalLateAuxiliaryErrors.decay 12
  filter_upwards [NativeMainIncomingAllFive.meanSquare rh grh (ε/2) (half_pos ep),NativeMainIncomingAllFive.priced rh grh,
    PhysicalRationalNonunit.original rh 1 zero_lt_one,incomingRootGuard,MainRoutedRational.actualGuards,
    OriginalWeightedExcess.exponentialReserve 7 0 1 (by norm_num) (by norm_num) zero_lt_one,
    decay.eventually (gt_mem_nhds (show (0:ℝ)<ε/384 by positivity))] with N square tail nonunit root guard price tiny
  intro j s n band deg rough q qc G mon irr fd base large sp f u ν mass c Z
  letI : Fact q.val.Prime:=⟨(incomingData q).1⟩
  let E:=(D N)^(-7*B N)
  let old:=fun Q r (t : ZMod q.val) xs=>NativeMainEarlyIncomingCount.count N j s q.val Q r t (f Q r) xs
  let b:=primeBias (M N)
  let flag:=fun Q (_ : ℕ) (_ : ZMod q.val) (_ : List (Option ℤ))=>bad N Q
  obtain ⟨cp,ml,energy⟩:=square j s n band deg rough q qc G mon irr fd base large sp
  have ht:=(tail j s n band deg rough q qc G mon irr fd base large sp).2.2
  obtain ⟨q2,qσ,qsmall⟩:=root q
  have z0 (Q : ℕ) : 0≤bad N Q:=by unfold bad;split <;> norm_num
  have bd : ν flag≤6*E:=by
    apply (MainInternalMarked.weighted u (M N) f q2 qσ qsmall (fun Q _ _=>bad N Q) (fun Q _ _ _ _ _=>z0 Q)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤6)
    apply (PrintedMainOriginalCountLimit.slopeMarginal q.val (M N) (bad N) z0).trans
    exact nonunit.trans (by simpa only [one_mul,neg_one_mul,add_zero,neg_mul,E] using price)
  have ene:=orderedOnMarks u (M N) f (fun Q r t xs=>(Z Q r t xs-c*b Q)^2)
    (fun Q r t xs=>(old Q r t xs-c*b Q)^2+(4*c^2)*flag Q r t xs) (by
      intro Q hQ r _ t xs _
      dsimp only [Z,count,old,flag,bad]
      split
      · simp only [mul_zero,add_zero,le_refl]
      · simp only [mul_one,zero_sub,neg_sq,mul_pow]
        have h:=NativeJointRoutedBound.bias (guard j s band).fieldLarge hQ
        have b2:=pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 2
        have p:=mul_le_mul_of_nonneg_left b2 (sq_nonneg c)
        linarith only [p,sq_nonneg (NativeMainEarlyIncomingCount.count N j s q.val Q r t (f Q r) xs-c*b Q)])
  rw [addOnMarks,scaleOnMarks] at ene
  have tt:=orderedOnMarks u (M N) f (fun Q r t xs=>fail c (Z Q r t xs-c*b Q))
    (fun Q r t xs=>fail c (old Q r t xs-c*b Q)+flag Q r t xs) (by
      intro Q _ r _ t xs _
      dsimp only [Z,count,old,flag,bad]
      split
      · simp only [add_zero,le_refl]
      · unfold fail
        split <;> split <;> norm_num)
  rw [addOnMarks] at tt
  have mp:=(by norm_num : (0:ℝ)<1/8).trans_le ml
  have denom:=mul_pos mp (sq_pos_of_pos cp)
  have raw:=(div_le_iff₀ denom).mp energy
  have debit:=mul_le_mul_of_nonneg_left bd (mul_nonneg (by norm_num : (0:ℝ)≤4) (sq_nonneg c))
  have room:=mul_le_mul_of_nonneg_right (show E≤ε/384 from tiny.le) (sq_nonneg c)
  have allowed:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ml ep.le) (sq_nonneg c)
  refine ⟨cp,ml,(div_le_iff₀ denom).mpr ?_,?_⟩
  · change ν (fun Q r t xs=>(Z Q r t xs-c*b Q)^2)≤ε*(mass*c^2)
    have rc : ν (fun Q r t xs=>(old Q r t xs-c*b Q)^2)≤(ε/2)*(mass*c^2):=raw
    change ν (fun Q r t xs=>(Z Q r t xs-c*b Q)^2)≤ν (fun Q r t xs=>(old Q r t xs-c*b Q)^2)+4*c^2*ν flag at ene
    linarith only [ene,rc,debit,room,allowed]
  · have ot : ν (fun Q r t xs=>fail c (old Q r t xs-c*b Q))≤NativeMainIncomingAllFive.C*E:=ht
    change ν (fun Q r t xs=>fail c (Z Q r t xs-c*b Q))≤ν (fun Q r t xs=>fail c (old Q r t xs-c*b Q))+ν flag at tt
    exact (tt.trans (add_le_add ot bd)).trans_eq (by ring)
end PrintedIncomingObserved
#print axioms PrintedIncomingObserved.original
