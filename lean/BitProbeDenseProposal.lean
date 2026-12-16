module

public import BitProbeDenseTree

@[expose] public section

/-! Astra 6.2. Read the same physical probe coefficients and select the
same root after the bounded dense split tree. -/
namespace BitProbeDenseProposal

open Polynomial SignedCertificates
open NativeProbePrimeAddress (Choice value)
open NativeProbeLiteralProposal (Guard RootTape Tape wordSize root_width index)
open BitCantorDenseCoefficients (poly fromFn from_fn)
open BitProbeDenseArithmetic (Word monic monic_value start start_value)
open scoped Polynomial
set_option maxHeartbeats 6800000
set_option maxRecDepth 23000

def reduced {d : ℕ} (F : FieldIncidences.Form d) (p : ℕ) : Word (p:=p) :=
  fromFn (fun i=>((F i:ℤ):ZMod p))

theorem reduced_value {d : ℕ} (F : FieldIncidences.Form d) (p : ℕ) :
    poly (reduced F p)=NativeProbeOrderedRoots.reduced (NativeSampledPolynomial.ofForm F) p := by
  simp only [reduced,from_fn,CoefficientFibres.pack,NativeProbeOrderedRoots.reduced,NativeSampledPolynomial.ofForm,
    Polynomial.map_sum,Polynomial.map_monomial]
  rfl

def fieldRun {α : ℕ} (F : FieldIncidences.Form α) (x d b : ℕ)
    (a : Choice x) (hp : (value a).Prime) (t : RootTape x d b) : Option (List (ZMod (value a))) :=
  letI : Fact (value a).Prime := ⟨hp⟩
  let g := monic (reduced F (value a))
  BitProbeDenseTree.tree d b d (BitProbeDenseTree.push (start g) ⟨[],[]⟩)
    (NativeProbeLazyRoots.read (wordSize x d) d b b d (root_width x d a) t)

theorem fieldRun_value {α : ℕ} (F : FieldIncidences.Form α) (x d b : ℕ)
    (a : Choice x) (hp : (value a).Prime) (t : RootTape x d b) : fieldRun F x d b a hp t=
      NativeProbeOperationalRoots.fieldRun (NativeSampledPolynomial.ofForm F) x d b a hp t := by
  letI : Fact (value a).Prime := ⟨hp⟩
  simp only [fieldRun,NativeProbeOperationalRoots.fieldRun,BitProbeDenseTree.tree_value,
    BitProbeDenseTree.push_value,start_value,monic_value,reduced_value]
  rfl

def rootList {α : ℕ} (F : FieldIncidences.Form α) (x d b : ℕ)
    (a : Choice x) (hp : (value a).Prime) (H : Guard (NativeSampledPolynomial.ofForm F) x d)
    (t : RootTape x d b) : Option (List (Probe (NativeSampledPolynomial.ofForm F))) :=
  match seen : fieldRun F x d b a hp t with
  | none=>none
  | some roots=>
    let good := (NativeProbeOperationalRoots.fieldRun_eq (NativeSampledPolynomial.ofForm F) x d b a hp H t).symm.trans
      ((fieldRun_value F x d b a hp t).symm.trans seen)
    let probes : List (Probe (NativeSampledPolynomial.ofForm F)) :=
      roots.pmap (fun r hr=>⟨value a,hp,r,hr⟩)
        (NativeProbeLiteralProposal.fieldRun_valid (NativeSampledPolynomial.ofForm F) x d b a hp H t good)
    some (probes.mergeSort (fun u v=>Nat.pair u.r.val u.p≤Nat.pair v.r.val v.p))

theorem rootList_value {α : ℕ} (F : FieldIncidences.Form α) (x d b : ℕ)
    (a : Choice x) (hp : (value a).Prime) (H : Guard (NativeSampledPolynomial.ofForm F) x d)
    (t : RootTape x d b) : rootList F x d b a hp H t=
      NativeProbeOperationalRoots.rootList (NativeSampledPolynomial.ofForm F) x d b a hp H t := by
  have h := fieldRun_value F x d b a hp t
  unfold rootList NativeProbeOperationalRoots.rootList
  split <;> split
  · rfl
  · next ha rs hb => exact False.elim (Option.some_ne_none _ (hb.symm.trans (h.symm.trans ha)))
  · next rs ha hb => exact False.elim (Option.some_ne_none _ (ha.symm.trans (h.trans hb)))
  · next a' ha b' hb =>
    have eq : a'=b' := Option.some.inj (ha.symm.trans (h.trans hb))
    subst b'
    rfl

def withPrime {α : ℕ} (F : FieldIncidences.Form α) (x d b : ℕ) (test : ℕ→Bool)
    (correct : ∀p,test p=true↔p.Prime) (H : Guard (NativeSampledPolynomial.ofForm F) x d)
    (t : Tape x d b) : Option (Probe (NativeSampledPolynomial.ofForm F)) :=
  if hp : test (value t.1)=true then do
    let roots ← rootList F x d b t.1 ((correct _).mp hp) H t.2.2
    let i ← index x d b t.2.1
    roots[i.val]?
  else none

theorem withPrime_value {α : ℕ} (F : FieldIncidences.Form α) (x d b : ℕ) (test : ℕ→Bool)
    (correct : ∀p,test p=true↔p.Prime) (H : Guard (NativeSampledPolynomial.ofForm F) x d)
    (t : Tape x d b) : withPrime F x d b test correct H t=
      NativeProbeOperationalRoots.withPrime (NativeSampledPolynomial.ofForm F) x d b test correct H t := by
  simp only [withPrime,NativeProbeOperationalRoots.withPrime,rootList_value]

end BitProbeDenseProposal

set_option linter.hashCommand false in
#print axioms BitProbeDenseProposal.withPrime_value
