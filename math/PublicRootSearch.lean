module

public import BinaryFieldTargets
public import RootHeight
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. A deterministic finite public square search with a public stopping precision. -/
open Polynomial BinaryReconstruction
open scoped Classical
namespace PublicRootSearch

variable {g : ℤ[X]}

noncomputable def reduced (hg : g.Monic) (s : AdjoinRoot g) := AdjoinRoot.modByMonicHom hg s

theorem reducedDegree (hg : g.Monic) (degree : 2≤g.natDegree) (s : AdjoinRoot g) :
    (reduced hg s).natDegree<g.natDegree := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective s
  rw [reduced,AdjoinRoot.modByMonicHom_mk]
  apply natDegree_modByMonic_lt _ hg
  rintro rfl
  simp at degree

def rounds (B : ℤ) := (B+1).natAbs.size.size

theorem enough (B : ℤ) : B+1 < (2:ℤ)^(2^rounds B) := by
  let n := (B+1).natAbs
  have h : n<2^(2^n.size.size) := (Nat.lt_size_self n).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.lt_size_self n.size).le)
  have hh : (n:ℤ)<(2:ℤ)^(2^rounds B) := by exact_mod_cast h
  exact Int.le_natAbs.trans_lt hh

/-- Bit precision of the final modulus; a squaring overshoot costs at most
twice the length of the public bound, up to one bit. -/
theorem exponentBound (B : ℤ) : 2^rounds B ≤ 2*((B+1).natAbs.size+1) := by
  let n := (B+1).natAbs.size
  change 2^n.size≤2*(n+1)
  cases h : n.size with
  | zero => simp only [pow_zero]; omega
  | succ k =>
    have le : 2^k≤n := Nat.lt_size.mp (by omega)
    rw [pow_succ]; omega

noncomputable def target (_hg : g.Monic) (U : ℤ[X]) : AdjoinRoot g :=
  AdjoinRoot.mk g ((derivative g)^2*U)

theorem seedFound (hg : g.Monic) (degree : 2≤g.natDegree)
    [hir : Fact (Irreducible (BinaryFieldTargets.bin g))] (U : ℤ[X]) (s : AdjoinRoot g)
    (sq : s^2=target hg U) (unit : OrderResidues.reduce g 2 (target hg U)≠0) :
    let V := reduced hg (AdjoinRoot.mk g U)
    ∃ a y b : Code g, valid hg (target hg U) a y b ∧ branch hg (target hg U) (rounds (RootHeight.bound g V)) a y b=s := by
  intro V
  let p := reduced hg s
  have vp : AdjoinRoot.mk g V=AdjoinRoot.mk g U := AdjoinRoot.mk_leftInverse hg _
  have sp : AdjoinRoot.mk g p=s := AdjoinRoot.mk_leftInverse hg _
  have dvd : g ∣ p^2-(derivative g)^2*V := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,map_mul,map_pow,map_pow,vp,sp,sq]
    simp only [target,map_mul,map_pow,sub_self]
  have bound (i : Fin g.natDegree) := RootHeight.integerHeight g p V hg hir.out
    (reducedDegree hg degree s) (reducedDegree hg degree _) dvd (i:ℕ)
  apply BinaryReconstruction.completeSeed hg _ _ sq unit
  intro i
  change |p.coeff i|+1<_
  exact (add_le_add_left (bound i) 1).trans_lt (enough _)

noncomputable def seeds (hg : g.Monic) (U : ℤ[X]) : List (Code g × Code g × Code g) := by
  classical
  exact ((Finset.univ : Finset (Code g × Code g × Code g)).toList).filter
    (fun t => decide (valid hg (target hg U) t.1 t.2.1 t.2.2))

noncomputable def candidates (hg : g.Monic) (U : ℤ[X]) : List (AdjoinRoot g) :=
  let k := rounds (RootHeight.bound g (reduced hg (AdjoinRoot.mk g U)))
  (seeds hg U).map (fun t =>
    branch hg (target hg U) k t.1 t.2.1 t.2.2)

noncomputable def recover (hg : g.Monic) (U : ℤ[X]) : Option (AdjoinRoot g) := by
  classical
  exact (candidates hg U).find? (fun t => decide (t^2=target hg U))

theorem candidateCount (hg : g.Monic) (U : ℤ[X]) :
    (candidates hg U).length≤8^g.natDegree := by
  classical
  rw [candidates,List.length_map,← numberOfBranches,← Finset.card_univ,← Finset.length_toList]
  apply List.length_filter_le

theorem sound (hg : g.Monic) (U : ℤ[X]) (s : AdjoinRoot g) (h : recover hg U=some s) :
    s^2=target hg U := by
  classical
  have h' := List.find?_some (p:=fun x : AdjoinRoot g => decide (x^2=target hg U)) h
  exact of_decide_eq_true h'

theorem succeeds (hg : g.Monic) (degree : 2≤g.natDegree)
    [Fact (Irreducible (BinaryFieldTargets.bin g))] (U : ℤ[X])
    (sq : ∃ s : AdjoinRoot g, s^2=target hg U)
    (unit : OrderResidues.reduce g 2 (target hg U)≠0) :
    ∃ s, recover hg U=some s ∧ s^2=target hg U := by
  classical
  obtain ⟨t,ht⟩ := sq
  obtain ⟨a,y,b,hv,h⟩ := seedFound hg degree U t ht unit
  have mem : t∈candidates hg U := List.mem_map.mpr ⟨(a,y,b),List.mem_filter.mpr ⟨by simp,decide_eq_true hv⟩,h⟩
  cases e : recover hg U with
  | some z => exact ⟨z,rfl,sound hg U z e⟩
  | none =>
    have hn := (List.find?_eq_none.mp e) t mem
    exact (hn (decide_eq_true ht)).elim

#print axioms succeeds
#print axioms candidateCount
#print axioms exponentBound
end PublicRootSearch
