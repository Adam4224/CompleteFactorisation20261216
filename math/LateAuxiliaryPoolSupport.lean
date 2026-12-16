module

public import LateAuxiliaryOrderedPivot
public import OriginalFiniteCoefficientLaw
public import PhysicalUnmarkedLaw

@[expose] public section

/-! Astra 6.2. Raw draws at every slot of the actual late auxiliary pool
have the bounded coefficient support and the exact original Q,r domain. -/
noncomputable section
namespace LateAuxiliaryPoolSupport
open Finset FifthIncoming FifthIncomingPublic FifthWindowCase
open LateAuxiliarySchedule
open OriginalAuxiliaryPool (FieldDraw one pool)
open LateAuxiliaryOrderedPivot (supported)
open OriginalFiniteCoefficientLaw (vectors coordinate)
open FiniteExpectation OriginalFieldLaw
open FiniteGaussianCost (radius points)
open OriginalFiniteCoefficientLaw (choices push empty)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

private theorem vectorSupport {σ k : ℕ} (sp : 0<σ) (kp : 0<k) (n : ℕ)
    {xs : List (Option ℤ)} (h : xs∈(vectors σ k sp kp n).support) :
    xs.length=n ∧ ∀i : ℕ,(drawCoordinate xs i).natAbs≤radius σ k := by
  induction n generalizing xs with
  | zero =>
    have e : xs=[] := mem_singleton.mp h
    subst xs
    exact ⟨rfl,fun i=>by simp [drawCoordinate]⟩
  | succ n ih =>
    rw [vectors] at h
    unfold push at h
    letI : DecidableEq (List (Option ℤ)) := Classical.decEq _
    obtain ⟨z,member,rfl⟩ := mem_image.mp h
    change z∈(coordinate σ k sp kp).support.sigma (fun _=>(vectors σ k sp kp n).support) at member
    obtain ⟨a,b⟩:=mem_sigma.mp member
    have hz:=ih b
    refine ⟨by simp only [List.length_cons,hz.1],?_⟩
    intro i
    cases i with
    | zero =>
      have x : z.1∈choices σ k := a
      cases e : z.1 with
      | none => simp [drawCoordinate,e]
      | some t =>
        have x' : t∈points σ k := by simpa [choices,e] using x
        obtain ⟨tl,tu⟩ := mem_Icc.mp x'
        have up : t.natAbs≤radius σ k := by omega
        simpa [drawCoordinate,e] using up
    | succ i =>
      simpa only [drawCoordinate,List.getElem?_cons_succ] using hz.2 i

variable {j N n : ℕ} (large : 64≤N.size) (env : 0<envSize (fieldHeight j N))

abbrev coefficient := vectors (AuxiliaryPrintedScales.noise N) N.size (Nat.pow_pos (by decide))
  ((by decide : 0<64).trans_le large) (n+2)

abbrev original := joint (PhysicalUnmarkedLaw.rational (fieldHeight j N) env)
  (fun _=>coefficient (n:=n) large)

abbrev trip (z : Tape (ℕ×ℕ) (List (Option ℤ))) : FieldDraw := (z.1.1,z.1.2,z.2)

theorem supportedOriginal {z : Tape (ℕ×ℕ) (List (Option ℤ))}
    (hz : z∈(original (n:=n) large env).support) : supported (trip z) j N n := by
  change z∈(PhysicalUnmarkedLaw.rational (fieldHeight j N) env).support.sigma
    (fun _=>(coefficient (n:=n) large).support) at hz
  obtain ⟨qr,c⟩:=mem_sigma.mp hz
  obtain ⟨q,r⟩:=mem_product.mp qr
  have b := vectorSupport (σ:=AuxiliaryPrintedScales.noise N) (k:=N.size)
    (Nat.pow_pos (by decide)) ((by decide : 0<64).trans_le large) (n+2) c
  exact ⟨q,r,b.2,b.1⟩

theorem mean (F : FieldDraw→ℝ) : (original (n:=n) large env).mean (F∘trip)=
    one (AuxiliaryActualRootLaw.sampler N large) (fieldHeight j N) (n+2) F := by
  change (joint (PhysicalUnmarkedLaw.rational (fieldHeight j N) env) (fun _=>coefficient (n:=n) large)).mean
    (fun z=>F (z.1.1,z.1.2,z.2))=AuxiliaryCleanTape.tapeMean (AuxiliaryActualRootLaw.sampler N large) (fieldHeight j N) (n+2) _
  rw [AuxiliaryCleanTape.tapeEq]
  refine (PhysicalUnmarkedLaw.integrate (coefficient (n:=n) large) (fieldHeight j N) env (fun Q r xs=>F (Q,r,xs))).trans ?_
  apply congrArg (originalMean (fieldHeight j N))
  funext Q r
  exact OriginalFiniteCoefficientLaw.original _ _ _ _ _ _

include env in
theorem supported_mono (m : ℕ) {F G : List FieldDraw→ℝ}
    (h : ∀xs,(∀z∈xs,supported z j N n) → F xs≤G xs) :
    pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight j N) (n+2) m F≤
    pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight j N) (n+2) m G := by
  induction m generalizing F G with
  | zero => exact h [] (by simp)
  | succ m ih =>
    simp only [pool,←mean large env]
    apply (original (n:=n) large env).mono
    intro z hz
    apply ih
    intro xs hs
    apply h
    intro t ht
    rcases List.mem_cons.mp ht with rfl|other
    · exact supportedOriginal large env hz
    · exact hs t other

end LateAuxiliaryPoolSupport
set_option linter.hashCommand false in
#print axioms LateAuxiliaryPoolSupport.supported_mono
