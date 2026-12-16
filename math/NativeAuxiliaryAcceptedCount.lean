module

public import NativeAuxiliaryAcceptedTransfer
public import NativeAuxiliaryAcceptedGuards
public import NativeAuxiliaryAcceptedInputs
import all AuxiliaryPrintedNativeMoments

@[expose] public section

/-! Astra 6.2. Bind the actual twenty-row auxiliary observed counts to
the normalized raw rational/root law and the accepted setup law. -/
noncomputable section
namespace NativeAuxiliaryAcceptedCount

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open PhysicalPointTest AuxiliaryFiniteTransfer
open AuxiliaryCompletedLaw (observed)
open AuxiliarySquareExpansion (mass)
open AuxiliaryPrintedNativeMoments (hits weight lowerConstant lowerConstant_pos)
open PhysicalAuxiliaryCountLaw (tape completed)
open PhysicalAcceptedMoments (accept)
open NativeAuxiliaryAcceptedMeasure (Address Joint)
open NativeAuxiliaryAcceptedTransfer NativeAuxiliaryAcceptedGuards
open FiniteExpectation OriginalFieldLaw
open FifthOwnRationalPopulation (envLower timeTop)
open scoped Classical BigOperators Topology
open private admissibleLabel from AuxiliaryPrintedNativeMoments
open PhysicalFieldSetup (stopFailure)
set_option maxHeartbeats 6600000
set_option maxRecDepth 17500

abbrev Word := List (Option ℤ)

def countTape {n q e : ℕ} (R : Row) (N p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (o : Request e)
    (Q r : ℕ) (s : ZMod q) (xs : Word) :=
  observed (hits R N p f o Q r s) (completed xs)

theorem tapeRange {n q e : ℕ} (R : Row) (N p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (o : Request e) (Q : ℕ) (t : ℕ×ZMod q) (xs : Word) :
    0≤countTape R N p f o Q t.1 t.2 xs ∧
    countTape R N p f o Q t.1 t.2 xs≤
      AuxiliaryOriginalMoment.count q p (alphabet mainD a N) (height d N)
        (alphabet d (value R.width) N) Q t := by
  unfold countTape
  cases completed (d:=n+2) xs with
  | none => exact ⟨le_rfl,Nat.cast_nonneg _⟩
  | some v => exact AuxiliaryPrintedNativeMoments.hitsRange R N p f o Q t.1 t.2 v

theorem readMean {n q Q r N : ℕ} (jp : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) (F : (Fin (n+2)→ℤ)→ℝ) :
    (tape (Q:=Q) (r:=r) N jp f s).mean (fun x=>observed F (completed x))=
      finite (Q:=Q) (r:=r) N f s F := by
  rw [PhysicalAuxiliaryCountLaw.integrate N jp f s mp,
    AuxiliaryCompletedLaw.ofZero (Q:=Q) (r:=r) N f s (observed F) rfl]
  rfl

theorem readSecond {n q Q r N : ℕ} (jp : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) (F : (Fin (n+2)→ℤ)→ℝ) :
    (tape (Q:=Q) (r:=r) N jp f s).mean (fun x=>(observed F (completed x))^2)=
      finite (Q:=Q) (r:=r) N f s (fun x=>(F x)^2) := by
  rw [←readMean (Q:=Q) (r:=r) jp f s mp]
  apply FiniteExpectation.Law.congr
  intro x _
  cases completed (d:=n+2) x <;> simp [observed]

theorem forbidden {N n Q r : ℕ} [NeZero N] (f : FieldIncidences.Form (n+2))
    (bad : ¬IsUnit (Q:ZMod N)) (xs : Word) : ¬accept (N:=N) Q r f xs := by
  have gcd : ((Q:ZMod N).val.gcd N)≠1 :=
    fun h=>bad ((GuardedPublicDependency.gcd_eq_one_iff (Q:ZMod N)).mp h)
  unfold accept PhysicalFieldSetup.run
  by_cases z : (Q:ZMod N)=0
  · have e : GuardedPublicDependency.guardUnit (Q:ZMod N)=.error .zero := by
      unfold GuardedPublicDependency.guardUnit
      rw [dif_neg gcd,dif_pos z]
    rw [e]
    intro h
    cases h
  · have e : GuardedPublicDependency.guardUnit (Q:ZMod N)=.error
        (.factor ((Q:ZMod N).val.gcd N) (PublicComplete.guard _ z bad)) := by
      unfold GuardedPublicDependency.guardUnit
      rw [dif_neg gcd,dif_neg z]
    rw [e]
    intro h
    cases h

theorem forbiddenProbability {N n Q r : ℕ} [NeZero N] (P : Law Word)
    (f : FieldIncidences.Form (n+2)) (bad : ¬IsUnit (Q:ZMod N)) :
    P.prob (accept (N:=N) Q r f)=0 := by
  rw [Law.prob]
  simp only [forbidden f bad,if_false,P.mean_const]

theorem avgRationalBound {q M : ℕ} [NeZero q] (env : 0<envSize M)
    (F : ℕ→ℝ) (nn : ∀Q,0≤F Q) :
    avg q M (fun Q _=>F Q)≤originalMean M (fun Q _=>F Q) := by
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  apply (div_le_iff₀ (mul_pos env qp)).mpr
  have per (Q : ℕ) : (∑_t∈labels q M Q,F Q)≤(offsets M).card*(q:ℝ)*F Q := by
    have sub : labels q M Q⊆((offsets M) ×ˢ (univ : Finset (ZMod q))) := filter_subset _ _
    have h := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>nn Q)
    simpa only [sum_const,card_product,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul] using h
  apply (sum_le_sum (fun Q (_ : Q∈fieldPrimes M)=>per Q)).trans_eq
  simp only [originalMean,sum_const,nsmul_eq_mul]
  have a : (∑Q∈fieldPrimes M, ((offsets M).card:ℝ)*(q:ℝ)*F Q)=
      (∑Q∈fieldPrimes M,((offsets M).card:ℝ)*F Q)*q := by
    rw [sum_mul]
    apply sum_congr rfl
    intro Q _
    ring
  rw [a,←mul_assoc,div_mul_cancel₀ _ env.ne']

def globalC (ω : ℝ) : ℝ := 8*15604/(lowerConstant/(96*AuxiliaryOuterBand.factor ω))^2
def fibreC (ω : ℝ) : ℝ := 8*(15604*(2*AuxiliaryOuterBand.factor ω/lowerConstant)^2+
  AuxiliaryOuterBand.factor ω/lowerConstant)

theorem globalCpos (ω : ℝ) : 0<globalC ω := by
  have h : 0<AuxiliaryOuterBand.factor ω := (exp_pos _).trans_le (le_max_left _ _)
  have k := lowerConstant_pos
  unfold globalC
  positivity

theorem fibreCnonneg (ω : ℝ) : 0≤fibreC ω := by
  have h : 0<AuxiliaryOuterBand.factor ω := (exp_pos _).trans_le (le_max_left _ _)
  have k := lowerConstant_pos
  unfold fibreC
  positivity

def machine {N n q e : ℕ} [NeZero N] [NeZero q] (jp : 0<N.size)
    (R : Row) (p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (o : Request e)
    (env : 0<envSize (height d N)) (wp : 0<avg q (height d N) (weight N f))
    (w0 : ∀Q∈fieldPrimes (height d N),∀t∈labels q (height d N) Q,0≤weight N f Q t) :
    Experiment Word q (height d N) where
  w := weight N f
  nonneg := w0
  env := env
  wm := wp
  localLaw z := tape (Q:=z.1) (r:=z.2.1) N jp (f z.1 z.2.1) z.2.2
  A z := accept (N:=N) z.1 z.2.1 (f z.1 z.2.1)
  Z z := countTape R N p f o z.1 z.2.1 z.2.2

private theorem originalPositive {q M : ℕ} [NeZero q]
    {W Cnt Mu : ℕ→(ℕ×ZMod q)→ℝ} {k m : ℝ}
    (kp : 0<k) (mp : 0<m) (wl : (1:ℝ)/8≤avg q M W)
    (facts : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤W Q t ∧ W Q t≤3 ∧ 0≤Cnt Q t ∧ k*Cnt Q t≤Mu Q t)
    (rare : avg q M (fun Q t=>if Cnt Q t<m/2 then 1 else 0)≤1/48) :
    0<avg q M (fun Q t=>W Q t*Mu Q t) := by
  let J := fun Q t=>if Cnt Q t<m/2 then (1:ℝ) else 0
  let u := k*(m/2)
  have up : 0<u := mul_pos kp (half_pos mp)
  have comp := avgMono (q:=q) (M:=M)
    (f:=fun Q t=>u*W Q t) (g:=fun Q t=>W Q t*Mu Q t+(3*u)*J Q t)
    (fun Q hQ t ht=>by
      obtain ⟨w0,w3,cn,low⟩ := facts Q hQ t ht
      by_cases h : Cnt Q t<m/2
      · have a := mul_le_mul_of_nonneg_left w3 up.le
        have b := mul_nonneg w0 ((mul_nonneg kp.le cn).trans low)
        simp only [J,if_pos h,mul_one]
        linarith only [a,b]
      · have a := (mul_le_mul_of_nonneg_left (le_of_not_gt h) kp.le).trans low
        have b := mul_le_mul_of_nonneg_left a w0
        simp only [J,if_neg h,mul_zero,add_zero]
        exact (mul_comm _ _).le.trans b)
  rw [avgScale,avgAdd,avgScale] at comp
  have a := mul_le_mul_of_nonneg_left wl up.le
  have b := mul_le_mul_of_nonneg_left rare (show 0≤3*u by positivity)
  linarith only [comp,a,b,up]

end NativeAuxiliaryAcceptedCount
