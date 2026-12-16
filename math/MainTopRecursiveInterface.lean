module

public import MainRecursivePrice
public import MainRoutedTopClean

@[expose] public section

/-! Astra 6.2. Charge the complete descendant tree to actual lost smooth
source points in each of the two source windows routed to the top box. -/
noncomputable section
namespace MainTopRecursiveInterface
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthIncomingPublic FifthIncomingAllPrimes MainRoutedSchedule FifthSourceIncidence
open MainActualRecursiveMass MainActualRecursiveTree
open MainRoutedRational (lowEdge)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

def asInternal {N n : ℕ} (deg : n+2=mainDegree N) {F : Polynomial (ZMod 2)}
    (monic : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
    (base : BaseFamily N n (M N) F) : OriginalMainLocalCount.BaseFamily N n := fun Q hQ r hr =>
  let h := base.valid Q hQ r hr
  { c := base.c Q r, b := base.e Q r, anchor := deg ▸ h.1, digits := deg ▸ h.2.1,
    bits := h.2.2.1, evaluation := h.2.2.2.1, binary := by rw [h.2.2.2.2]; exact irr,
    monic := by rw [h.2.2.2.2]; exact monic, degree := by rw [h.2.2.2.2]; exact fd }

private theorem supported {n q m : ℕ} [NeZero q] (u : Sampler) (f g : ℕ→ℕ→FieldIncidences.Form n)
    (z : MainSelectedBand.MarkFunction q ℝ)
    (eq : ∀Q∈fieldPrimes m,∀r∈offsets m,f Q r=g Q r) : markedMean u m f z=markedMean u m g z := by
  unfold markedMean originalMean
  congr 1
  apply sum_congr rfl
  intro Q hQ
  apply sum_congr rfl
  intro r hr
  dsimp only
  rw [eq Q hQ r hr]

def rootMass {n : ℕ} (u : Sampler) (m : ℕ) (f : ℕ→ℕ→FieldIncidences.Form n) (bad : Mask) (q : ℕ) : ℝ :=
  if h : q.Prime then
    letI : NeZero q := ⟨h.ne_zero⟩
    markedMean u m f (fun Q r (s : ZMod q) xs=> if bad q Q r s xs then 1 else 0)
  else 0

private theorem evalMass {n q : ℕ} (prime : q.Prime) (u : Sampler) (m : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form n) (bad : Mask) :
    letI : NeZero q := ⟨prime.ne_zero⟩
    rootMass u m f bad q=markedMean u m f (fun Q r (s : ZMod q) xs=>if bad q Q r s xs then 1 else 0) := by
  simp only [rootMass,dif_pos prime]

theorem positive {n : ℕ} (u : Sampler) (m : ℕ) (f : ℕ→ℕ→FieldIncidences.Form n) (bad : Mask)
    (q : ℕ) : 0≤rootMass u m f bad q := by
  by_cases p : q.Prime
  · letI : NeZero q := ⟨p.ne_zero⟩
    rw [evalMass p]
    have z := scaleOnMarks u m f 0 (fun _ _ (_ : ZMod q) _=>(1:ℝ))
    simp only [zero_mul] at z
    apply z.symm.le.trans
    apply orderedOnMarks
    intro Q _ r _ s xs _
    split <;> norm_num
  · simp only [rootMass,dif_neg p,le_refl]

def prefactor (N : ℕ) := sqrt (66+624*(N.size:ℝ)^30760)*(D N)^(194:ℝ)

theorem fromMass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (b n : ℕ),route j=0 → Bands N j b → n+2=mainDegree N →
      (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (bad : Mask),
      let u := originalSampler N large sp
      let μ := rootMass u (M N) base.form bad
      let S := incomingPrimes N
      originalLoss u (fun q : Incoming N=>q.val) (fun q=>bad q.val) N n (lowEdge b) base.form≤
        prefactor N*(sqrt (∑q∈S,1/(q:ℝ))*sqrt (∑q∈S,(1/(q:ℝ))*μ q)) := by
  filter_upwards [MainRoutedTopEnergy.original rh grh,MainRoutedTopDebit.guards rh,geometry] with N en guards geom
  intro j b n top band deg rough F monic irr fd base large sp bad u μ S
  let P := lowEdge b
  letI : ∀q : Incoming N,Fact q.val.Prime := fun q=>⟨(incomingData q).1⟩
  obtain ⟨yp,τ,bounds⟩ := guards j b top band
  have cond (q : Incoming N) := bounds q.val (incomingData q).1.pos (incomingData q).2.2
  have h := averaged u (fun q : Incoming N=>q.val) (fun q=>bad q.val) yp
    (fun Q hQ q=>(cond q).1 Q hQ) (fun q=>(cond q).2.1)
    (fun q=>rough q.val (incomingData q).1 (cond q).2.2)
    (fun p hp=>(τ p hp).le) base.form (fun Q hQ r hr=>(base.valid Q hQ r hr).2.2.2.1)
  have price0 : 0≤prefactor N := mul_nonneg (sqrt_nonneg _) (rpow_nonneg (zero_le_one.trans geom.1) _)
  have each (q : Incoming N) : markedIncidence u N n q.val P base.form (bad q.val)≤
      prefactor N*((1/(q.val:ℝ))*sqrt (μ q.val)) := by
    have a := FifthIncomingDebit.debitAtRoot large sp base.form (fun _ _ _ _ _ _=>True) (bad q.val) (μ q.val)
      (evalMass (incomingData q).1 u (M N) base.form bad).symm.le
      (en j b n top band deg rough q F monic irr fd base large sp (fun _ _ _ _ _ _=>True))
    rw [abs_of_nonneg (div_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) (Nat.cast_nonneg _))] at a
    exact a.trans_eq (by dsimp only [prefactor];ring)
  have sum := sum_le_sum (s:=(univ : Finset (Incoming N))) (fun q _=>each q)
  rw [←mul_sum,show (univ : Finset (Incoming N))=S.attach from univ_eq_attach _,
    sum_attach S (fun q=>(1/(q:ℝ))*sqrt (μ q))] at sum
  exact h.trans (sum.trans (mul_le_mul_of_nonneg_left (ShortDescent.reciprocalCS S μ
    (fun q _=>positive u (M N) base.form bad q)) price0))

private theorem totalEq {N n : ℕ} (u : Sampler) (A : OriginalMainLocalCount.BaseFamily N n)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Mask)
    (same : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),f Q r=OriginalMainLocalCount.fieldForm A Q r) :
    (∑q∈incomingPrimes N,(1/(q:ℝ))*rootMass u (M N) f bad q)=total (firstBits N) u A bad := by
  change _=∑q∈incomingPrimes N,label u A bad q
  apply sum_congr rfl
  intro q hq
  have pr : q.Prime := (mem_filter.mp hq).2
  letI : NeZero q := ⟨pr.ne_zero⟩
  let Z := fun Q r (s : ZMod q) xs => if bad q Q r s xs then (1:ℝ) else 0
  have e := supported (q:=q) u f (OriginalMainLocalCount.fieldForm A) Z same
  simp only [rootMass,label,dif_pos pr,MainPrintedDirectFailure.mass]
  change (1/(q:ℝ))*markedMean u (M N) f Z=markedMean u (M N) (OriginalMainLocalCount.fieldForm A) Z/(q:ℝ)
  rw [e]
  ring

theorem recursive (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (b n : ℕ),route j=0 → Bands N j b → (deg : n+2=mainDegree N) →
      (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (monic : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A := asInternal deg monic irr fd base
      let u := originalSampler N large sp
      let bad := failedTree A N.size.size (firstBits N)
      originalLoss u (fun q : Incoming N=>q.val) (fun q=>bad q.val) N n (lowEdge b) base.form≤
        prefactor N*sqrt (∑q∈incomingPrimes N,1/(q:ℝ))*sqrt ((D N)^(-3*B N)) := by
  filter_upwards [fromMass rh grh,MainRecursivePrice.cumulative rh grh,geometry] with N bound cum geom
  intro j b n top band deg rough F monic irr fd base large sp A u bad
  have core := cum n (firstBits N) deg (le_max_left _ _) le_rfl rough A large sp
  let S := incomingPrimes N
  let μ := rootMass u (M N) base.form bad
  have eq := totalEq u A base.form bad (fun Q hQ r hr=>
    (OriginalMainLocalCount.fieldForm_at A hQ hr).symm)
  have main := bound j b n top band deg rough F monic irr fd base large sp bad
  have price0 : 0≤prefactor N := mul_nonneg (sqrt_nonneg _) (rpow_nonneg (zero_le_one.trans geom.1) _)
  change originalLoss _ _ _ _ _ _ _ ≤prefactor N*(sqrt _*sqrt (∑q∈S,(1/(q:ℝ))*μ q)) at main
  change (∑q∈S,(1/(q:ℝ))*μ q)=total (firstBits N) u A bad at eq
  rw [eq,←mul_assoc] at main
  exact main.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt core) (mul_nonneg price0 (sqrt_nonneg _)))

end MainTopRecursiveInterface
#print axioms MainTopRecursiveInterface.recursive
