module

public import NativeProbeSplitTree
public import ProbeRootEnumeration
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-! Astra 6.2. Deterministic order of the roots produced by the actual
modular splitting tree. A comparison bijection on root addresses keeps
the original ideal probe law, including addresses beyond the list. -/
noncomputable section
namespace NativeProbeOrderedRoots

open NativeProbeSplitCore SignedCertificates Polynomial
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000

variable {f : ℤ[X]}

def key (q : Probe f) : ℕ := Nat.pair q.r.val q.p

theorem key_injective : Function.Injective (key (f:=f)) := by
  intro q r eq
  cases q with
  | mk p hp x hx =>
    cases r with
    | mk z hz y hy =>
      have vals := Nat.pair_eq_pair.mp eq
      have same : p=z := vals.2
      subst z
      letI : NeZero p := ⟨hp.ne_zero⟩
      have rr : x=y := ZMod.val_injective p vals.1
      subst y
      rfl

def order (s : List (Probe f)) : List (Probe f) :=
  List.mergeSort s (fun a b=>key a≤key b)

theorem order_perm (s : List (Probe f)) : (order s).Perm s :=
  List.mergeSort_perm _ _

theorem order_eq_of_perm (s t : List (Probe f)) (h : s.Perm t) : order s=order t := by
  let r : Probe f→Probe f→Prop := fun a b=>key a≤key b
  haveI : Std.Antisymm r := ⟨fun _ _ a b=>key_injective (le_antisymm a b)⟩
  haveI : Std.Total r := ⟨fun _ _=>le_total _ _⟩
  haveI : IsTrans (Probe f) r := ⟨fun _ _ _=>le_trans⟩
  exact ((order_perm s).trans (h.trans (order_perm t).symm)).eq_of_pairwise'
    (List.pairwise_mergeSort' r s) (List.pairwise_mergeSort' r t)

abbrev reduced (f : ℤ[X]) (p : ℕ) := f.map (algebraMap ℤ (ZMod p))

theorem linear_member (f : ℤ[X]) {p : ℕ} [Fact p.Prime] (hn : reduced f p≠0) (r : ZMod p) :
    r ∈ (linearStart (normalize (reduced f p))).roots ↔ aeval r f=0 := by
  have hm := monic_normalize hn
  rw [mem_roots (start_linear _ hm).monic.ne_zero,start_roots _ hm,
    ← dvd_iff_isRoot,dvd_normalize_iff,dvd_iff_isRoot]
  simp only [IsRoot,eval_map,aeval_def]

theorem tags_sound (f : ℤ[X]) (p d attempts : ℕ) (hp : p.Prime)
    (hn : reduced f p≠0) (t : NativeProbeSplitTree.Tape p d attempts d) :
    letI : Fact p.Prime := ⟨hp⟩
    ∀ rs, NativeProbeSplitTree.enumerate (normalize (reduced f p)) d attempts t=some rs →
      ∀ r∈rs, aeval r f=0 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro rs h r m
  have state := NativeProbeSplitTree.enumerate_sound _ (monic_normalize hn) d attempts t h
  exact (linear_member f hn r).mp (by rw [←state]; exact m)

def execute (f : ℤ[X]) (p d attempts : ℕ) (hp : p.Prime)
    (hn : reduced f p≠0) (t : NativeProbeSplitTree.Tape p d attempts d) : Option (List (Probe f)) :=
  letI : Fact p.Prime := ⟨hp⟩
  match he : NativeProbeSplitTree.enumerate (normalize (reduced f p)) d attempts t with
  | none => none
  | some rs => some (order (rs.pmap (fun r hr=>⟨p,hp,r,hr⟩) (tags_sound f p d attempts hp hn t rs he)))

theorem execute_failed (f : ℤ[X]) (p d attempts : ℕ) (hp : p.Prime)
    (hn : reduced f p≠0) (t : NativeProbeSplitTree.Tape p d attempts d) :
    letI : Fact p.Prime := ⟨hp⟩
    execute f p d attempts hp hn t=none ↔
      NativeProbeSplitTree.enumerate (normalize (reduced f p)) d attempts t=none := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold execute
  split <;> simp_all only [Option.some_ne_none]

theorem ordered_of_multiset (f : ℤ[X]) (p : ℕ) (hp : p.Prime)
    (hn : reduced f p≠0) (rs : List (ZMod p))
    (valid : ∀r∈rs,aeval r f=0)
    (state : letI : Fact p.Prime := ⟨hp⟩
      (rs : Multiset (ZMod p))=(linearStart (normalize (reduced f p))).roots) :
    order (rs.pmap (fun r hr=>⟨p,hp,r,hr⟩) valid)=order (ProbeRootEnumeration.roots f p) := by
  letI : Fact p.Prime := ⟨hp⟩
  apply order_eq_of_perm
  let tag (r : ZMod p) (hr : aeval r f=0) : Probe f := ⟨p,hp,r,hr⟩
  let tt := rs.pmap tag valid
  change tt.Perm (ProbeRootEnumeration.roots f p)
  have nt : tt.Nodup := by
    apply List.Nodup.pmap (f:=tag) (l:=rs) (fun _ _ _ _ h=> ZMod.val_injective p (congrArg (fun a : Probe f=>a.r.val) h))
    change (rs : Multiset (ZMod p)).Nodup
    rw [state]
    exact nodup_roots (start_linear _ (monic_normalize hn)).separable
  apply List.perm_ext_iff_of_nodup nt (ProbeRootEnumeration.no_duplicates f p) |>.mpr
  intro q
  obtain ⟨z,hz,y,hy⟩ := q
  constructor
  · intro m
    obtain ⟨r,hr,hq⟩ := List.mem_pmap.mp m
    have e : tag r _ = ⟨z,hz,y,hy⟩ := hq
    cases e
    exact ProbeRootEnumeration.complete f _ hn
  · intro m
    have eqp := ProbeRootEnumeration.prime_label f p _ m
    change z=p at eqp
    subst z
    apply List.mem_pmap.mpr
    refine ⟨y,?_,rfl⟩
    change y ∈ (rs : Multiset (ZMod p))
    rw [state]
    exact (linear_member f hn y).mpr hy

theorem execute_sound (f : ℤ[X]) (p d attempts : ℕ) (hp : p.Prime)
    (hn : reduced f p≠0) (t : NativeProbeSplitTree.Tape p d attempts d) (qs : List (Probe f))
    (h : execute f p d attempts hp hn t=some qs) : qs=order (ProbeRootEnumeration.roots f p) := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold execute at h
  split at h
  · cases h
  next rs he =>
    injection h with eq
    rw [←eq]
    exact ordered_of_multiset f p hp hn rs _ (NativeProbeSplitTree.enumerate_sound _ (monic_normalize hn) d attempts t he)

section Indices
variable {S : Type*} [DecidableEq S] {a b : List S} (P : a.Perm b) {d : ℕ}

def changeRank (hd : a.length≤d) (i : Fin d) : Fin d :=
  if hi : i.val<a.length then
    ⟨b.idxOf a[i.val],
      (List.idxOf_lt_length_of_mem (P.mem_iff.mp (List.getElem_mem hi))).trans_le (P.length_eq ▸ hd)⟩
  else i

theorem get_changeRank (hd : a.length≤d) (i : Fin d) :
    b[(changeRank P hd i).val]?=a[i.val]? := by
  unfold changeRank
  split
  next h =>
    rw [List.getElem?_eq_getElem h]
    exact List.getElem?_idxOf (P.mem_iff.mp (List.getElem_mem h))
  next h =>
    rw [List.getElem?_eq_none (by omega : a.length≤ i.val),
      List.getElem?_eq_none (P.length_eq ▸ (by omega : a.length≤ i.val))]

theorem changeRank_injective (nd : a.Nodup) (hd : a.length≤d) :
    Function.Injective (changeRank P hd) := by
  intro i j h
  have geteq := (get_changeRank P hd i).symm.trans ((congrArg (fun k : Fin d=>b[k.val]?) h).trans
    (get_changeRank P hd j))
  by_cases hi : i.val<a.length
  · by_cases hj : j.val<a.length
    · rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.some.injEq] at geteq
      exact Fin.ext (nd.getElem_inj_iff.mp geteq)
    · rw [List.getElem?_eq_getElem hi,List.getElem?_eq_none (by omega)] at geteq
      cases geteq
  · by_cases hj : j.val<a.length
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_getElem hj] at geteq
      cases geteq
    · simpa only [changeRank,dif_neg hi,dif_neg hj] using h

def rankEquiv (nd : a.Nodup) (hd : a.length≤d) : Fin d ≃ Fin d :=
  Equiv.ofBijective (changeRank P hd) ⟨changeRank_injective P nd hd,
    Finite.injective_iff_surjective.mp (changeRank_injective P nd hd)⟩

theorem rank_lookup (nd : a.Nodup) (hd : a.length≤d) (i : Fin d) :
    b[(rankEquiv P nd hd i).val]?=a[i.val]? :=
  get_changeRank P hd i

end Indices
end NativeProbeOrderedRoots
