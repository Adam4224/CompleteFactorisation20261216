module

public import NativeProbeCappedDraw
public import NativeProbeSplitCore
public import NativeProbeSplitRate
public import NativeProbeFirstSuccess
public import NativeProbeFiniteCoupling

@[expose] public section

/-! Astra 6.2. An actual split node uses its fresh coefficient block,
keeps the first proper modular gcd split and has the printed exponential
failure bound regardless of the polynomial reached by earlier nodes. -/
noncomputable section
namespace NativeProbeNodeRate

open NativeProbeSplitCore NativeProbeSplitRate NativeProbeFirstSuccess
open PrivateVirtualUniform NativeProbeFiniteCoupling Polynomial Finset
open scoped BigOperators Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 13500

variable {p : ℕ} [Fact p.Prime]

def leaf (g : R (p:=p)) : List (ZMod p) :=
  if g.natDegree=1 then [-(g.coeff 0)] else []

theorem leaf_roots (g : R (p:=p)) (mono : g.Monic) (degree : g.natDegree≤1) :
    ((leaf g : List (ZMod p)) : Multiset (ZMod p)) = g.roots := by
  unfold leaf
  by_cases h : g.natDegree=1
  · rw [if_pos h]
    have eq : g=X-C (-(g.coeff 0)) := by simpa [sub_eq_add_neg] using mono.eq_X_add_C h
    conv_rhs => rw [eq,roots_X_sub_C]
    rfl
  · have z : g.natDegree=0 := by omega
    have eq : g=1 := eq_one_of_monic_natDegree_zero mono z
    rw [if_neg h,eq,roots_one]
    rfl

private theorem two_roots {g : R (p:=p)} (hg : Linear g) (degree : 2≤g.natDegree) :
    ∃s t : ZMod p, t≠s ∧ IsRoot g s ∧ IsRoot g t := by
  have c : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hg.separable),splits_iff_card_roots.mp hg.splits]
  have d : 1<g.roots.toFinset.card := by rw [c]; omega
  obtain ⟨s,hs,t,ht,ne⟩ := Finset.one_lt_card.mp d
  exact ⟨s,t,ne.symm,(mem_roots hg.monic.ne_zero).mp (Multiset.mem_toFinset.mp hs),
    (mem_roots hg.monic.ne_zero).mp (Multiset.mem_toFinset.mp ht)⟩

abbrev Tail (p d : ℕ) := Fin (d-2)→ZMod p
abbrev Attempt (p d : ℕ) := Tail p d × (ZMod p×ZMod p)
abbrev NodeTape (p d attempts : ℕ) := Fin attempts→Attempt p d

def tailPolynomial (g : R (p:=p)) (d : ℕ) (t : Tail p d) : R (p:=p) :=
  ∑ i : Fin (d-2), if i.val+2<g.natDegree then monomial (i.val+2) (t i) else 0

def polynomial (g : R (p:=p)) (d : ℕ) (t : Attempt p d) : R (p:=p) :=
  C t.2.1 + C t.2.2 * X + tailPolynomial g d t.1

def trial (g : R (p:=p)) (d : ℕ) (t : Attempt p d) : Option (R (p:=p)×R (p:=p)) :=
  NativeProbeSplitCore.step g (polynomial g d t)

def attemptNode (g : R (p:=p)) (d attempts : ℕ) (coins : NodeTape p d attempts) :
    Option (R (p:=p)×R (p:=p)) := run (trial g d) attempts coins

theorem case_probability (g : R (p:=p)) (d : ℕ) (hg : Linear g) (degree : 2≤g.natDegree) (pb : 2<p)
    (hi : Tail p d) :
    prob (fun low : ZMod p×ZMod p=>trial g d (hi,low)=none) ≤ 7/9 := by
  obtain ⟨s,t,neq,hs,ht⟩ := two_roots hg degree
  have r := physical_attempt p pb g (tailPolynomial g d hi) s t neq hs ht
  let p₀ (z : ZMod p×ZMod p) := trial g d (hi,z) = none
  have good : (2/9:ℝ)≤prob (fun z=>¬p₀ z) := by
    refine r.trans (prob_mono ?_)
    intro z h
    have realize := step_exists g (polynomial g d (hi,z)) hg.monic h
    obtain ⟨q,r,hr⟩ := realize
    change ¬(trial g d (hi,z)=none)
    unfold trial
    rw [hr]
    exact Option.some_ne_none _
  rw [prob_compl] at good
  linarith only [good]

theorem raw_failure (g : R (p:=p)) (d : ℕ) (hg : Linear g) (degree : 2≤g.natDegree) (pb : 2<p) :
    prob (fun a : Attempt p d=>trial g d a=none) ≤ 7/9 := by
  rw [prob_prod (fun hi lo=>trial g d (hi,lo)=none)]
  refine (avg_mono (fun hi : Tail p d=>case_probability g d hg degree pb hi)).trans_eq ?_
  exact avg_const (A:=Tail p d) (7/9)

theorem node_failure (g : R (p:=p)) (d attempts : ℕ) (hg : Linear g) (degree : 2≤g.natDegree) (pb : 2<p) :
    prob (fun coins : NodeTape p d attempts=>attemptNode g d attempts coins=none) ≤ (7/9:ℝ)^attempts := by
  unfold attemptNode
  rw [exhaustion]
  exact pow_le_pow_left₀ (prob_nonnegative _) (raw_failure g d hg degree pb) _

theorem node_sound (g : R (p:=p)) (d attempts : ℕ) (hg : Linear g)
    {coins : NodeTape p d attempts} {q r : R (p:=p)}
    (done : attemptNode g d attempts coins=some (q,r)) :
    Linear q ∧ Linear r ∧ q*r=g ∧ 0<q.natDegree ∧ 0<r.natDegree ∧
      q.natDegree+r.natDegree=g.natDegree := by
  obtain ⟨i,hi⟩ := NativeProbeCappedDraw.successful_address (trial g d) attempts coins done
  exact step_properties g (polynomial g d (coins i)) hg q r hi

end NativeProbeNodeRate
