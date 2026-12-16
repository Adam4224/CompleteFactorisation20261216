module

public import PhysicalOpenedEpoch
import all OriginalAuxiliaryPool
import all OriginalPhysicalSetupCoverage
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. Integrate a continued stopped-epoch payoff on the
original field law. A factor at initialization has payoff one. -/
noncomputable section
namespace PhysicalOriginalEpochLaw
open Filter Real FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open AuxiliaryPrintedScales AuxiliaryPrintedProfile OriginalAuxiliaryPool OriginalPhysicalSetupPool
open PhysicalReturnedMain PhysicalReturnedSlots
open OriginalPhysicalSetupSelected (Seeds)
open MainExecutedCoefficientSupport (Allowed supportedOfReads)
open PrivateVirtualUniform (indicator)
open scoped Classical Topology BigOperators
open private onSupportMono oneAdd from OriginalPhysicalSetupPool
open private one_const from OriginalAuxiliaryPool
open private poolAdd from OriginalPhysicalSetupCoverage
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000
variable {N n m : ℕ} (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)

abbrev J (f : FieldDraw→List FieldDraw→ℝ) := joined (originalSampler N large sp)
    (AuxiliaryActualRootLaw.sampler N large) (M N) (height d N) (n+2) (m+2) N.size f

private theorem oneMain (f g : FieldDraw→ℝ) (h : ∀a,mainSupport N n a → f a≤g a) :
    one (originalSampler N large sp) (M N) (n+2) f≤one (originalSampler N large sp) (M N) (n+2) g := by
  apply originalMono
  intro Q hQ r hr
  dsimp only
  rw [originalSamplerTape,originalSamplerTape]
  apply onSupportMono sp ((by decide : 0<64).trans_le large)
  intro xs len reads
  exact h (Q,r,xs) ⟨hQ,hr,supportedOfReads N xs reads,len⟩

private theorem oneAux (f g : FieldDraw→ℝ) (h : ∀a,auxSupport N m a → f a≤g a) :
    one (AuxiliaryActualRootLaw.sampler N large) (height d N) (m+2) f≤
    one (AuxiliaryActualRootLaw.sampler N large) (height d N) (m+2) g := by
  apply originalMono
  intro Q hQ r hr
  apply onSupportMono (Nat.pow_pos (by decide : 0<2) (n:=⌈sqrt (N.size:ℝ)⌉₊)) ((by decide : 0<64).trans_le large)
  intro xs len reads
  exact h (Q,r,xs) ⟨hQ,hr,AuxiliaryPhysicalTapeSupport.ofReads N xs reads,len⟩

private theorem auxPool (k : ℕ) (f g : List FieldDraw→ℝ)
    (h : ∀as,as.length=k → (∀x∈as,auxSupport N m x) → f as≤g as) :
    pool (AuxiliaryActualRootLaw.sampler N large) (height d N) (m+2) k f≤
    pool (AuxiliaryActualRootLaw.sampler N large) (height d N) (m+2) k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl (by simp)
  | succ k ih =>
    apply oneAux large
    intro a ha
    apply ih
    intro as len supp
    exact h (a::as) (by simp [len]) (fun x hx=>by rcases List.mem_cons.mp hx with rfl|hx;exact ha;exact supp _ hx)

theorem compare (f g : FieldDraw→List FieldDraw→ℝ)
    (h : ∀a,mainSupport N n a → ∀as,as.length=N.size → (∀x∈as,auxSupport N m x) → f a as≤g a as) :
    J (n:=n) (m:=m) large sp f≤J (n:=n) (m:=m) large sp g := by
  apply oneMain large sp
  intro a ha
  exact auxPool large N.size _ _ (h a ha)

private theorem poolScale (s : Sampler) (M n : ℕ) (c : ℝ) (k : ℕ) (f : List FieldDraw→ℝ) :
    pool s M n k (fun xs=>c*f xs)=c*pool s M n k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    unfold pool
    simp_rw [ih]
    apply AuxiliaryCleanTape.scale

theorem integrated {S : Seeds N n m} [NeZero N] (dn : n+2=mainDegree N) (pos : 0<N)
    (mainEnv : 0<envSize (M N)) (auxEnv : 0<envSize (height d N)) (u b : ℝ) (up : 0≤u)
    (pay : FieldDraw→List FieldDraw→ℝ) (loss : J (n:=n) (m:=m) large sp
      (fun a as=>indicator (PhysicalFieldsSupply.loss S dn pos a as))≤b)
    (step : ∀a,mainSupport N n a → ∀as,as.length=N.size → (∀x∈as,auxSupport N m x) →
      u≤pay a as+u*indicator (PhysicalFieldsSupply.loss S dn pos a as)) :
    u*(1-b)≤J (n:=n) (m:=m) large sp pay := by
  let bad:=fun a as=>indicator (PhysicalFieldsSupply.loss S dn pos a as)
  let main:=originalSampler N large sp
  let aux:=AuxiliaryActualRootLaw.sampler N large
  let A:=one main (M N) (n+2)
  let B:=pool aux (height d N) (m+2) N.size
  have money:=compare large sp (fun _ _=>u) (fun a as=>pay a as+u*bad a as) step
  change A (fun _=>B (fun _=>u))≤A (fun a=>B (fun as=>pay a as+u*bad a as)) at money
  change u*(1-b)≤A (fun a=>B (pay a))
  change A (fun a=>B (bad a))≤b at loss
  dsimp only [A,B] at money
  simp_rw [pool_const _ _ _ auxEnv,poolAdd,poolScale] at money
  rw [one_const _ _ _ mainEnv,oneAdd] at money
  have scale := AuxiliaryCleanTape.scale main (M N) (n+2) u (fun Q r xs=>B (bad (Q,r,xs)))
  change A (fun a=>u*B (bad a))=u*A (fun a=>B (bad a)) at scale
  change u≤A (fun a=>B (pay a))+A (fun a=>u*B (bad a)) at money
  rw [scale] at money
  linarith only [money,mul_le_mul_of_nonneg_left loss up]
end PhysicalOriginalEpochLaw
#print axioms PhysicalOriginalEpochLaw.integrated
