module

public import PhysicalJointPrimeMoments
public import PhysicalEarlyPrimeLimit
public import MainCommonPrintedBase

@[expose] public section

/-! Astra 6.2. Deterministic first and second moments of the actual tagged count, on the original and accepted draws. -/
noncomputable section
namespace PhysicalEarlyDeterministicMoments
open Filter Real Finset FifthIncoming FifthWindowCase IntegerInputScales OriginalMainLocalCount
open MainRoutedSchedule FifthOwnRationalPopulation PhysicalAcceptedMoments MainCommonPrintedBase OriginalFieldLaw
open FiniteExpectation PhysicalJointPrimeMoments
open scoped Classical Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

def Fits {Ω : Type*} (P : Law Ω) (Z : Ω→ℝ) (m ε : ℝ) : Prop :=
  |P.mean Z/m-first|≤ε ∧ |P.mean (fun z=>(Z z)^2)/m^2-second|≤ε ∧
    |P.mean (fun z=>(Z z)^2)/(P.mean Z)^2-second/first^2|≤ε

private theorem assemble {Ω : Type*} (P : Law Ω) (Z b : Ω→ℝ) (m ε h : ℝ)
    (mp : 0<m) (hp : 0<h) (hu : h≤1) (cost : 6*h≤ε)
    (ratio : ∀a v : ℝ,|a-first|≤6*h → |v-second|≤6*h → |v/a^2-second/first^2|≤ε)
    (bounds : ∀z∈P.support,|b z|≤2)
    (one : |P.mean b-first|≤h) (two : |P.mean (fun z=>(b z)^2)-second|≤h)
    (err : P.mean (fun z=>(Z z/m-b z)^2)≤h^2) : Fits P Z m ε := by
  let X:=fun z=>Z z/m
  obtain ⟨a,v⟩:=PhysicalPrimeMomentTransfer.compare P X b h hp.le bounds err
  have ma:|P.mean X-first|≤6*h:=(abs_sub_le _ (P.mean b) _).trans ((add_le_add a one).trans (by linarith only [hp]))
  have ss : h^2≤h:=by simpa only [sq,one_mul] using mul_le_mul_of_nonneg_right hu hp.le
  have mv:|P.mean (fun z=>(X z)^2)-second|≤6*h:=(abs_sub_le _ (P.mean (fun z=>(b z)^2)) _).trans
    ((add_le_add v two).trans (by linarith only [ss]))
  have rr:=ratio _ _ ma mv
  have maEq : P.mean X=P.mean Z/m:=by
    have id : X=(fun z=>(1/m)*Z z):=by funext;dsimp [X];ring
    rw [id,P.mean_scale];ring
  have mvEq : P.mean (fun z=>(X z)^2)=P.mean (fun z=>(Z z)^2)/m^2:=by
    have id : (fun z=>(X z)^2)=(fun z=>(1/m^2)*(Z z)^2):=by funext;dsimp [X];ring
    rw [id,P.mean_scale];ring
  rw [maEq] at ma rr
  rw [mvEq] at mv rr
  refine ⟨ma.trans cost,mv.trans cost,?_⟩
  have id : (P.mean (fun z=>(Z z)^2)/m^2)/(P.mean Z/m)^2=P.mean (fun z=>(Z z)^2)/(P.mean Z)^2:=by
    by_cases a : P.mean Z=0
    · simp [a]
    · field_simp [mp.ne',a]
  rwa [id] at rr

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n : ℕ) (j : Fin 5) (p : ℕ) (dn : n+2=mainDegree N),j.val<3 → Tagged N j p →
    ∀{F : Polynomial (ZMod 2)} (mon : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (fieldHeight N) F)
      (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (mp : 0<envSize (fieldHeight N)),
    let M:=fieldHeight N
    let P:=OriginalFiniteCoefficientLaw.vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
    let J:=joint (PhysicalUnmarkedLaw.rational M mp) (fun _=>P)
    let f:=fieldForm (internal dn mon irr fd base)
    let X:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>
      ((MainRoutedRaw.ordinaryPoints N n j p z.1.1 z.1.2 (f z.1.1 z.1.2) z.2).card:ℝ)
    let v:=reference (rationalCutoff N) M (sourceWidth N j) p*MainRoutedEarlyNormalization.density N j 1
    let pass:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>accept (N:=N) z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2
    Fits J X v ε ∧ Fits (conditioned J pass) X v ε := by
  obtain ⟨d,dp,rad⟩:=PhysicalPrimeMomentTransfer.ratioRadius first second ε firstPos ep
  let h:=min 1 (min d ε/6)
  have hp : 0<h:=lt_min zero_lt_one (div_pos (lt_min dp ep) (by norm_num))
  have hu : h≤1:=min_le_left _ _
  have hh : 6*h≤min d ε:=by linarith only [(min_le_right 1 (min d ε/6) : h≤min d ε/6)]
  have cost:=hh.trans (min_le_right d ε)
  have size:=hh.trans (min_le_left d ε)
  have ratio (a b : ℝ) (ma : |a-first|≤6*h) (mb : |b-second|≤6*h) :=
    rad a b (ma.trans size) (mb.trans size)
  filter_upwards [PhysicalJointPrimeMoments.original rh h hp,PhysicalJointPrimeMoments.guarded rh h hp,
    PhysicalEarlyPrimeLimit.original rh grh (h^2/2) (half_pos (sq_pos_of_pos hp))] with N prime guard error
  intro nz odd rough n j p dn early tag F mon irr fd base sp jp mp M P J f X v pass
  let b:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>PhysicalSourceRationalCentre.scale M z.1.1
  have prime0:=prime P mp
  obtain ⟨half,bounds,one,two⟩:=guard odd rough dn base sp jp mp
  have e:=error n j p dn early tag rough (internal dn mon irr fd base)
  have vp : 0<v:=e.1
  let Z:=fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n j p Q r (f Q r) xs).card:ℝ)
  have exactSquare : J.mean (fun z=>(X z/v-b z)^2)≤h^2/2:=by
    have identity:=PhysicalUnmarkedLaw.integrate P M mp (fun Q r xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2)
    have per (Q r : ℕ) : P.mean (fun xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2)=
        DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
          (fun xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2):=
      OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
    simp_rw [per] at identity
    exact identity.le.trans e.2
  have guardedSquare : (conditioned J pass).mean (fun z=>(X z/v-b z)^2)≤h^2:=(PhysicalPrimeSetupTransfer.square J pass (fun x=>X x/v) b (h^2/2) half exactSquare).trans_eq (by ring)
  have pbound (z) (hz : z∈J.support) : |b z|≤2:=by
    have bd:=prime0.1 z hz
    exact (abs_of_nonneg bd.1).le.trans bd.2
  exact ⟨assemble J X b v ε h vp hp hu cost ratio pbound prime0.2.1 prime0.2.2
      (exactSquare.trans (div_le_self (sq_nonneg _) (by norm_num))),
    assemble (conditioned J pass) X b v ε h vp hp hu cost ratio bounds one two guardedSquare⟩

end PhysicalEarlyDeterministicMoments
#print axioms PhysicalEarlyDeterministicMoments.original
