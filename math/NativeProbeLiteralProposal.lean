module

public import NativeProbeRootProbability
public import NativeProbePrimeAddress

@[expose] public section

/-! Astra 6.2. One literal bounded prime/root proposal. Its comparison
changes only the uniform root rank and uses no root search oracle in the
executed path. -/
noncomputable section
namespace NativeProbeLiteralProposal

open NativeProbeBinaryScalar NativeProbeOrderedRoots NativeProbePrimeAddress
open PrivateVirtualUniform NativeProbeFiniteCoupling Polynomial Finset SignedCertificates
open scoped Classical BigOperators
set_option maxHeartbeats 3400000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 2200

structure Guard (f : ℤ[X]) (x d : ℕ) : Prop where
  x_pos : 0<x
  degree : f.natDegree≤d
  size : 2≤d
  large : ∀ a : Choice x, 2<value a
  good : ∀ a : Choice x,reduced f (value a)≠0

variable (f : ℤ[X]) (x d b : ℕ)

abbrev wordSize := max (width x) (width d)
abbrev IndexTape := NativeProbeBinaryScalar.Tape (wordSize x d) b
abbrev RootTape := NativeProbeLazyRoots.WordTape (wordSize x d) d b b d
abbrev Tape := Choice x × (IndexTape x d b × RootTape x d b)
abbrev Aug := Choice x × ((IndexTape x d b × Fin d) × RootTape x d b)

theorem root_width (a : Choice x) : width (value a)≤wordSize x d :=
  ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr ((mem_Ioc.mp (member a)).2.trans (covers x))).trans
    (le_max_left _ _)

def index (t : IndexTape x d b) : Option (Fin d) :=
  draw d (wordSize x d) b (le_max_right _ _) t

def fieldRun (a : Choice x) (hp : (value a).Prime) (_H : Guard f x d) (t : RootTape x d b) :
    Option (List (ZMod (value a))) :=
  letI : Fact (value a).Prime := ⟨hp⟩
  NativeProbeRootProbability.execute (normalize (reduced f (value a))) (wordSize x d) d b (root_width x d a) t

theorem fieldRun_sound (a : Choice x) (hp : (value a).Prime) (H : Guard f x d) (t : RootTape x d b)
    {rs : List (ZMod (value a))} (h : fieldRun f x d b a hp H t=some rs) :
    letI : Fact (value a).Prime := ⟨hp⟩
    (rs : Multiset (ZMod (value a)))=(NativeProbeSplitCore.linearStart (normalize (reduced f (value a)))).roots := by
  letI : Fact (value a).Prime := ⟨hp⟩
  exact NativeProbeLazyRoots.enumerate_sound _ (monic_normalize (H.good a)) d b _ h

theorem fieldRun_valid (a : Choice x) (hp : (value a).Prime) (H : Guard f x d) (t : RootTape x d b)
    {rs : List (ZMod (value a))} (h : fieldRun f x d b a hp H t=some rs) :
    ∀ r∈rs, aeval r f=0 := by
  letI : Fact (value a).Prime := ⟨hp⟩
  have eq := fieldRun_sound f x d b a hp H t h
  intro r hr
  exact (linear_member f (H.good a) r).mp (by rw [←eq]; exact hr)

def rootList (a : Choice x) (hp : (value a).Prime) (H : Guard f x d) (t : RootTape x d b) :
    Option (List (Probe f)) :=
  match eq : fieldRun f x d b a hp H t with
  | none => none
  | some rs =>
    some (order (rs.pmap (fun r hr=>⟨value a,hp,r,hr⟩) (fieldRun_valid f x d b a hp H t eq)))

theorem rootList_sound (a : Choice x) (hp : (value a).Prime) (H : Guard f x d) (t : RootTape x d b)
    {q : List (Probe f)} (h : rootList f x d b a hp H t=some q) :
    q=order (ProbeRootEnumeration.roots f (value a)) := by
  unfold rootList at h
  split at h
  · cases h
  next rs eq =>
    injection h with hq
    rw [←hq]
    exact ordered_of_multiset f (value a) hp (H.good a) rs _ (fieldRun_sound f x d b a hp H t eq)

theorem rootList_failure (a : Choice x) (hp : (value a).Prime) (H : Guard f x d) (t : RootTape x d b) :
    rootList f x d b a hp H t=none ↔ fieldRun f x d b a hp H t=none := by
  unfold rootList
  split <;> simp_all only [Option.some_ne_none]

def rank (a : Choice x) (H : Guard f x d) : Fin d ≃ Fin d :=
  rankEquiv (order_perm (ProbeRootEnumeration.roots f (value a)))
    ((order_perm (ProbeRootEnumeration.roots f (value a))).nodup_iff.mpr (ProbeRootEnumeration.no_duplicates _ _))
    ((order_perm (ProbeRootEnumeration.roots f (value a))).length_eq.le.trans
      ((ProbeRootEnumeration.length_le_degree f _).trans H.degree))

theorem sorted_lookup (a : Choice x) (H : Guard f x d) (i : Fin d) :
    (order (ProbeRootEnumeration.roots f (value a)))[i.val]? =
      (ProbeRootEnumeration.roots f (value a))[(rank f x d a H i).val]? :=
  (rank_lookup _ _ _ i).symm

def actual (H : Guard f x d) (t : Tape x d b) : Option (Probe f) :=
  if hp : (value t.1).Prime then do
    let roots ← rootList f x d b t.1 hp H t.2.2
    let i ← index x d b t.2.1
    roots[i.val]?
  else none

def actualTape (t : Aug x d b) : Tape x d b := (t.1,(t.2.1.1,t.2.2))

def ref (H : Guard f x d) (t : Aug x d b) : NativeProbeStoppedLaw.Raw x d :=
  rawEquiv x d (t.1,rank f x d t.1 H (fill (index x d b) t.2.1))

def rootFault (H : Guard f x d) (t : Tape x d b) : Prop :=
  ∃ hp : (value t.1).Prime, rootList f x d b t.1 hp H t.2.2=none

def fault (H : Guard f x d) (t : Aug x d b) : Prop :=
  rootFault f x d b H (actualTape x d b t) ∨ index x d b t.2.1.1=none

theorem agree (H : Guard f x d) (t : Aug x d b) (good : ¬fault f x d b H t) :
    actual f x d b H (actualTape x d b t) =
      NativeProbeStoppedLaw.trial (ProbeRootEnumeration.roots f) x d (ref f x d b H t) := by
  rcases t with ⟨a,⟨i,j⟩,rootBits⟩
  change ¬(rootFault f x d b H (a,(i,rootBits)) ∨ index x d b i=none) at good
  unfold actual NativeProbeStoppedLaw.trial ProbePopulation.proposal
  change (if hp : (value a).Prime then _ else none) =
    (if (value a).Prime then (ProbeRootEnumeration.roots f (value a))[_]? else none)
  by_cases hp : (value a).Prime
  · rw [dif_pos hp,if_pos hp]
    cases r : rootList f x d b a hp H rootBits with
    | none => exact False.elim (good (Or.inl ⟨hp,r⟩))
    | some rs =>
      have canon := rootList_sound f x d b a hp H rootBits r
      cases ix : index x d b i with
      | none => exact False.elim (good (Or.inr ix))
      | some k =>
        have indexEq := fill_on_success (index x d b) (i,j) k ix
        change (do
          let rs ← rootList f x d b a hp H rootBits
          let y ← index x d b i
          rs[y.val]?) = (ProbeRootEnumeration.roots f (value a))[
            (rank f x d a H (fill (index x d b) (i,j))).val]?
        rw [r,ix,indexEq]
        exact canon ▸ sorted_lookup f x d a H k
  · rw [dif_neg hp,if_neg hp]

theorem actual_sound (H : Guard f x d) (t : Tape x d b) {q : Probe f}
    (eq : actual f x d b H t=some q) : q∈NativeProbeProposalPopulation.population (ProbeRootEnumeration.roots f) x d := by
  obtain ⟨a,i,r⟩ := t
  unfold actual at eq
  by_cases hp : (value a).Prime
  · rw [dif_pos hp] at eq
    cases hh : rootList f x d b a hp H r with
    | none => rw [hh] at eq; cases eq
    | some rs =>
      cases ix : index x d b i with
      | none => rw [hh,ix] at eq; cases eq
      | some j =>
        let ext : Aug x d b := (a,((i,j),r))
        have safe : ¬fault f x d b H ext := by
          rintro (⟨_k,hk⟩|h)
          · exact Option.some_ne_none _ (hh.symm.trans hk)
          · exact Option.some_ne_none _ (ix.symm.trans h)
        have af := agree f x d b H ext safe
        let s := ref f x d b H ext
        exact (NativeProbeProposalPopulation.mem _ _ _).mpr
          ⟨s.val,s.property,af.symm.trans (by
            change actual f x d b H (a,i,r)=some q
            rw [actual,dif_pos hp]
            exact eq)⟩
  · rw [dif_neg hp] at eq
    cases eq

end NativeProbeLiteralProposal
