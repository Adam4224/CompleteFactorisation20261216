module

public import NativeProbeLiteralProposalLaw
public import NativeProbeIdealField
public import NativeProbeGridLaw

@[expose] public section

/-! Astra 6.2. The capped proposal and returned tuple on one actual
initialized polynomial, including all reached bit-word rejections. -/
noncomputable section
namespace NativeProbeLiteralField

open NativeProbeIdealField NativeProbeParameters NativeProbeInitializedTuple NativeProbeLiteralProposalLaw
open NativeProbeGridLaw NativeProbeRejectionTable NativeProbeFiniteCoupling
open PrivateVirtualUniform NativeInitializedField SignedCertificates Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 3500

private theorem first_agrees {A B S : Type*} (f : A→Option S) (g : B→Option S) (k : ℕ)
    (a : Fin k→A) (b : Fin k→B) (h : ∀ i,f (a i)=g (b i)) :
    NativeProbeFirstSuccess.run f k a=NativeProbeFirstSuccess.run g k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [NativeProbeFirstSuccess.run,h 0]
    cases g (b 0) with
    | none => exact ih (fun j=>a j.succ) (fun j=>b j.succ) (fun j=>h j.succ)
    | some _ => rfl

private theorem tag_agrees {S : Type*} (valid : S→Prop) {a b : Option S} (eq : a=b)
    (ha : ∀z,a=some z→valid z) (hb : ∀z,b=some z→valid z) :
    NativeProbeCappedDraw.tag valid a ha=NativeProbeCappedDraw.tag valid b hb := by cases eq; rfl

def tag_scan {A S : Type*} (population : Finset S) (scan : A→Option S) (m : ℕ)
    (sound : ∀a q,scan a=some q→q∈population) (t : Fin m→A) : Option (↥population) := by
  let out := NativeProbeFirstSuccess.run scan m t
  refine NativeProbeCappedDraw.tag (fun q=>q∈population) out ?_
  intro q h
  obtain ⟨i,hi⟩ := NativeProbeCappedDraw.successful_address scan m t h
  exact sound (t i) q hi

variable {N n : ℕ} (P : Proposal N n) (w : ℕ)

abbrev cycles (N : ℕ) := N.size^2
abbrev Raw := NativeProbeLiteralProposal.Tape (window P w) (n+2) (cycles N)
abbrev Aug := NativeProbeLiteralProposal.Aug (window P w) (n+2) (cycles N)
abbrev Tape := Fin (count P)→Fin (cap P w)→Raw P w

theorem physical_guard : NativeProbeLiteralProposal.Guard P.f (window P w) (n+2) := by
  have pr := ProbePrintedWindow.precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)
  obtain ⟨ten,_,_,_,_,_,_,vb⟩ := pr
  refine ⟨window_pos P w,P.degree.le,by omega,?_,?_⟩
  · intro a
    exact (ProbePrintedWindow.smaller_than_window (T:=prec P w) (N:=2) ten
      ((by decide : ProbeClassAllowance.bits (2*2)≤10).trans ten)).trans
        (Finset.mem_Ioc.mp (NativeProbePrimeAddress.member a)).1
  · intro a
    have abs := (Abound P w).trans_lt
      ((ProbePrintedWindow.smaller_than_window (T:=prec P w) (N:=V P w) ten vb).trans
        (Finset.mem_Ioc.mp (NativeProbePrimeAddress.member a)).1)
    have lead := ProbePrintedArithmetic.int_unit_of_lt P.leading_ne_zero abs
    intro z
    have q := congrArg (fun f : (ZMod (NativeProbePrimeAddress.value a))[X]=>f.coeff P.f.natDegree) z
    change (P.f.map (algebraMap ℤ (ZMod (NativeProbePrimeAddress.value a)))).coeff P.f.natDegree = _ at q
    change _=(0 : (ZMod (NativeProbePrimeAddress.value a))[X]).coeff P.f.natDegree at q
    rw [coeff_map,coeff_zero,←leadingCoeff,P.leading] at q
    exact lead q

theorem tape_live : Nonempty (Tape P w) := by
  letI : Nonempty (NativeProbePrimeAddress.Choice (window P w)) :=
    choice_live P.f (window P w) (n+2) (physical_guard P w)
  exact inferInstance

def trial (t : Raw P w) : Option (Probe P.f) :=
  NativeProbeLiteralProposal.actual P.f (window P w) (n+2) (cycles N) (physical_guard P w) t

section Scan
attribute [local irreducible] NativeProbeParameters.precision ProbePrintedWindow.xNat
  NativeProbeLiteralProposal.actual NativeProbeProposalPopulation.population
set_option maxHeartbeats 300000 in
theorem trial_sound (t : Raw P w) (q : Probe P.f) (h : trial P w t=some q) : q∈pop P w := by
  unfold trial at h
  have p := @NativeProbeLiteralProposal.actual_sound P.f (window P w) (n+2)
     (cycles N) (physical_guard P w) t q h
  unfold pop
  dsimp only [window,prec] at p
  generalize _r : ProbeRootEnumeration.roots P.f = rs at p ⊢
  generalize _x : ProbePrintedWindow.xNat (NativeProbeParameters.precision P w) = x at p ⊢
  exact p

def executeBlock (t : Fin (cap P w)→Raw P w) : Option (Population P w) :=
  tag_scan (pop P w) (trial P w) (cap P w) (trial_sound P w) t
end Scan

def run (t : Tape P w) : Option (Tuple P w) :=
  assemble (fun i=>executeBlock P w (t i))

def failure (N d : ℕ) : ℝ := NativeProbeLiteralProposalLaw.debit d (cycles N)

theorem close_to_ideal :
    prob (fun t : Tape P w=>Bad (Good P w) (run P w t)) ≤
      prob (fun t : NativeProbeIdealField.Tape P w=>Bad (Good P w) (NativeProbeIdealField.run P w t))
        +(count P:ℝ)*(cap P w:ℝ)*failure N (n+2) := by
  let H := physical_guard P w
  let act := NativeProbeLiteralProposal.actualTape (window P w) (n+2) (cycles N)
  let ref := NativeProbeLiteralProposal.ref P.f (window P w) (n+2) (cycles N) H
  let fa := NativeProbeLiteralProposal.fault P.f (window P w) (n+2) (cycles N) H
  letI : Nonempty (Aug P w) := by
    letI : Nonempty (NativeProbePrimeAddress.Choice (window P w)) := choice_live P.f (window P w) (n+2) H
    letI : Nonempty (Fin (n+2)) := ⟨⟨0,by omega⟩⟩
    exact inferInstance
  have agrees (t : Fin (count P)→Fin (cap P w)→Aug P w) (good : ∀ i j,¬fa (t i j)) :
      run P w (fun i j=>act (t i j))=NativeProbeIdealField.run P w (fun i j=>ref (t i j)) := by
    unfold run NativeProbeIdealField.run
    apply congrArg assemble
    funext i
    unfold executeBlock tag_scan NativeProbeIdealField.draw NativeProbeCappedDraw.draw
    apply tag_agrees
    apply first_agrees
    intro j
    exact NativeProbeLiteralProposal.agree P.f (window P w) (n+2) (cycles N) H (t i j) (good i j)
  have cmp := grid_compare_as (I:=Fin (count P)) (J:=Fin (cap P w)) (A:=Aug P w)
    (inferInstance : Fintype (Tape P w)) (inferInstance : Fintype (NativeProbeIdealField.Tape P w))
    act ref (run P w) (NativeProbeIdealField.run P w) (Bad (Good P w))
    (project P.f (window P w) (n+2) (cycles N) H) (ref_uniform P.f (window P w) (n+2) (cycles N) H)
    fa (failure N (n+2)) (fault_price P.f (window P w) (n+2) (cycles N) H) agrees
  rw [Fintype.card_fin,Fintype.card_fin] at cmp
  exact cmp

theorem bad_price {c : ℝ} (hc : 0<c) {β : Option ProbeExceptionalMass.Zero}
    (a : NativeProbeIdealField.Analytic P w c β) :
    prob (fun t : Tape P w=>Bad (Good P w) (run P w t)) ≤
      1/(128*(N.size+1):ℝ)+(count P:ℝ)*Real.exp (-(15/32)*(N.size:ℝ)^2) +
        (count P:ℝ)*(cap P w:ℝ)*failure N (n+2) := by
  apply (close_to_ideal P w).trans
  exact add_le_add_left (NativeProbeIdealField.bad_price P w hc a) _

end NativeProbeLiteralField
