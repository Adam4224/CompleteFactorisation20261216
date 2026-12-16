module

public import EllipticEpsteinDyadic
public import Mathlib.Data.Nat.Size
public import EllipticEpsteinGcd
public import EllipticKroneckerRoots
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! Astra 6.2. The genuine root Dirichlet series is dominated by the actual
weighted Epstein lattice series. Using primitive representations alone
suffices for the one-sided lower bound on the class number. -/

noncomputable section
namespace EllipticEpsteinPrimitive
open EllipticReducedKronecker EllipticGaussReduction EllipticGaussRepresentations
open EllipticEpsteinLattice EllipticEpsteinDyadic
open Finset Real
open scoped Classical BigOperators
set_option maxHeartbeats 5500000
set_option maxRecDepth 9000

def primitiveTerm (q : Form) (s : ℝ) (n : ℕ) : ℝ :=
  (Nat.card (Primitive q (n:ℤ)):ℝ)*(n:ℝ)^(-s)

def rootTerm (Δ : ℤ) (s : ℝ) (n : ℕ) : ℝ :=
  (if n=0 then 0 else (Nat.card (EllipticKroneckerRoots.ModRoots Δ n):ℝ))*(n:ℝ)^(-s)

def rootEnergy (Δ : ℤ) (s : ℝ) : ℝ := ∑' n : ℕ,rootTerm Δ s n

private theorem primNonzero {q : Form} {n : ℤ} (w : Primitive q n) :
    w.1.1≠0 ∨ w.1.2≠0 := by
  by_contra! h
  have g := w.2.1
  rw [h.1,h.2] at g
  simp only [Int.gcd_zero_left,Int.natAbs_zero] at g
  exact Nat.zero_ne_one g

private def embed {Δ : ℤ} (neg : Δ<0) (q : ↥(finiteForms Δ)) :
    (Σ n : ℕ,Primitive q.1 (n:ℤ)) → Σ k : ℕ,↥(shell q.1 k) := fun w=>by
  have r := membership.mp q.2
  have d0 : disc q.1<0 := r.1.trans_lt neg
  have pos := value_pos r.2.1 d0 (primNonzero w.2)
  rw [w.2.2.2] at pos
  have np : 0<w.1 := by exact_mod_cast pos
  let k := w.1.size-1
  have kp : k+1=w.1.size := Nat.sub_add_cancel ((Nat.size_pos.mpr np))
  have hi : w.1<2^(k+1) := by rw [kp]; exact Nat.lt_size_self _
  have lo : 2^k≤w.1 := (Nat.lt_size).mp (by dsimp only [k]; omega)
  let X := (2:ℝ)^(k+1)
  have X0 : 0≤X := by dsimp [X]; positivity
  have VX : realValue q.1 w.2.1.1 w.2.1.2≤X := by
    rw [←castValue,w.2.2.2,Int.cast_natCast]
    dsimp only [X]
    exact_mod_cast hi.le
  let a : Actual q.1 X := ⟨w.2.1,primNonzero w.2,VX⟩
  have bl := boxMember q.1 r.2.1 d0 X X0 a
  refine ⟨k,⟨⟨w.2.1.2,w.2.1.1⟩,mem_filter.mpr ⟨bl,?_⟩⟩⟩
  rw [w.2.2.2]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

private theorem embedCoords {Δ : ℤ} (neg : Δ<0) (q : ↥(finiteForms Δ))
    (w : Σ n : ℕ,Primitive q.1 (n:ℤ)) :
    ((embed neg q w).2.1.2,(embed neg q w).2.1.1)=w.2.1 := rfl

private theorem embedInj {Δ : ℤ} (neg : Δ<0) (q : ↥(finiteForms Δ)) :
    Function.Injective (embed neg q) := by
  rintro ⟨a,v⟩ ⟨b,w⟩ eq
  have e : v.1=w.1 := (embedCoords neg q ⟨a,v⟩).symm.trans
    ((congrArg (fun z : Σ k : ℕ,↥(shell q.1 k)=>(z.2.1.2,z.2.1.1)) eq).trans (embedCoords neg q ⟨b,w⟩))
  have ab : a=b := by
    have vv := v.2.2
    rw [e,w.2.2] at vv
    exact_mod_cast vv.symm
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext e)

private def shellWeight (q : Form) (s : ℝ) (v : Σ k : ℕ,↥(shell q k)) : ℝ :=
  (value q v.2.1.2 v.2.1.1:ℝ)^(-s)

private theorem shellWeightNonneg (q : Form) (s : ℝ) (v : Σ k : ℕ,↥(shell q k)) :
    0≤shellWeight q s v := by
  have n := (mem_filter.mp v.2.2).2.1
  have p : (0:ℤ)≤value q v.2.1.2 v.2.1.1 :=
    (show (0:ℤ)≤(2:ℤ)^v.1 by positivity).trans n
  exact rpow_nonneg (by exact_mod_cast p) _

theorem primitiveEnergy {Δ : ℤ} (neg : Δ<0) (q : ↥(finiteForms Δ)) {s : ℝ} (s1 : 1<s) :
    Summable (primitiveTerm q.1 s) ∧
      (∑'n : ℕ,primitiveTerm q.1 s n)≤energy q.1 s := by
  have r := membership.mp q.2
  have d0 : disc q.1<0 := r.1.trans_lt neg
  letI (n : ℕ) : Finite (Primitive q.1 (n:ℤ)) := by
    by_cases n0 : n=0
    · subst n
      letI : IsEmpty (Primitive q.1 ((0:ℕ):ℤ)) := ⟨fun v=>by
        have vp := value_pos r.2.1 d0 (primNonzero v)
        rw [v.2.2] at vp
        exact lt_irrefl _ vp⟩
      infer_instance
    · exact primitiveFinite neg (by exact_mod_cast Nat.pos_of_ne_zero n0) q
  letI (n : ℕ) : Fintype (Primitive q.1 (n:ℤ)) := Fintype.ofFinite _
  let F := shellWeight q.1 s
  have nF : ∀v,0≤F v := shellWeightNonneg q.1 s
  have shellFold (k : ℕ) : (∑'v : ↥(shell q.1 k),F ⟨k,v⟩)=term q.1 s k := by
    rw [tsum_fintype]
    change (∑v∈(shell q.1 k).attach,(value q.1 v.1.2 v.1.1:ℝ)^(-s))=_
    exact sum_attach _ (fun z : Σ _ : ℤ,ℤ=>(value q.1 z.2 z.1:ℝ)^(-s))
  have summ : Summable F := by
    refine (summable_sigma_of_nonneg nF).mpr ⟨fun _=>(hasSum_fintype _).summable,?_⟩
    simpa only [shellFold] using summableTerms q.1 r.2.1 d0 s1
  have repr (n : ℕ) : (∑'v : Primitive q.1 (n:ℤ),F (embed neg q ⟨n,v⟩))=primitiveTerm q.1 s n := by
    have weights (v : Primitive q.1 (n:ℤ)) : F (embed neg q ⟨n,v⟩)=(n:ℝ)^(-s) := by
      change (value q.1 v.1.1 v.1.2:ℝ)^(-s)=_
      rw [v.2.2,Int.cast_natCast]
    simp_rw [weights]
    rw [tsum_fintype,sum_const,nsmul_eq_mul,card_univ,←Nat.card_eq_fintype_card,primitiveTerm]
  have upperWhole : (∑'v,F (embed neg q v))≤∑'v,F v :=
    tsum_comp_le_tsum_of_inj summ nF (embedInj neg q)
  have sAll : Summable (fun v=>F (embed neg q v)) := summ.comp_injective (embedInj neg q)
  have fold : (∑' v,F v)=energy q.1 s := by
    rw [Summable.tsum_sigma' (fun _=>(hasSum_fintype _).summable) summ]
    exact tsum_congr shellFold
  have collapse : (∑'v,F (embed neg q v))=∑'n,primitiveTerm q.1 s n := by
    rw [Summable.tsum_sigma' (fun _=>(hasSum_fintype _).summable) sAll]
    exact tsum_congr repr
  have inner := ((summable_sigma_of_nonneg (fun v=>nF (embed neg q v))).mp sAll).2
  refine ⟨?_,?_⟩
  · simpa only [repr] using inner
  · rwa [collapse,fold] at upperWhole

theorem rootToWeighted {Δ : ℤ} (neg : Δ<0) (disc : Δ%4=0 ∨ Δ%4=1) {s : ℝ} (s1 : 1<s) :
    Summable (rootTerm Δ s) ∧
      rootEnergy Δ s≤∑q : ↥(finiteForms Δ),(weight q.1:ℝ)*energy q.1 s := by
  let U := ↥(finiteForms Δ)
  have nonneg (q : U) : 0≤(weight q.1:ℝ) := by
    apply Rat.cast_nonneg.mpr
    unfold weight
    split_ifs <;> norm_num
  have coeff (n : ℕ) : rootTerm Δ s n=∑q : U,(weight q.1:ℝ)*primitiveTerm q.1 s n := by
    by_cases n0 : n=0
    · subst n
      have em (q : U) : Nat.card (Primitive q.1 (0:ℤ))=0 := by
        have r := membership.mp q.2
        letI : IsEmpty (Primitive q.1 (0:ℤ)) := ⟨fun v=>by
          have vpos := value_pos r.2.1 (r.1.trans_lt neg) (primNonzero v)
          rw [v.2.2] at vpos
          exact (lt_irrefl _ vpos)⟩
        letI : Fintype (Primitive q.1 (0:ℤ)) := Fintype.ofIsEmpty
        rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]
      simp [rootTerm,primitiveTerm,em]
    letI : NeZero n := ⟨n0⟩
    have e := exactWeighted neg (show (0:ℤ)<(n:ℤ) by omega)
    rw [EllipticKroneckerRoots.actualRootCard disc n] at e
    have eq : (Nat.card (EllipticKroneckerRoots.ModRoots Δ n):ℝ)=
        ∑q : U,(weight q.1:ℝ)*(Nat.card (Primitive q.1 (n:ℤ)):ℝ) := by exact_mod_cast e
    rw [rootTerm,if_neg n0,eq,sum_mul]
    apply sum_congr rfl
    intro q _
    rw [primitiveTerm,mul_assoc]
  have sQ (q : U) : Summable (fun n=> (weight q.1:ℝ)*primitiveTerm q.1 s n) :=
    (primitiveEnergy neg q s1).1.mul_left _
  have fn : rootTerm Δ s=(fun n=>∑q : U,(weight q.1:ℝ)*primitiveTerm q.1 s n) := funext coeff
  have rootS : Summable (rootTerm Δ s) := by
    rw [fn]
    exact summable_sum (fun q _=>sQ q)
  refine ⟨rootS,?_⟩
  unfold rootEnergy
  rw [fn]
  rw [Summable.tsum_finsetSum (fun q _=>sQ q)]
  apply sum_le_sum
  intro q _
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (primitiveEnergy neg q s1).2 (nonneg q)

end EllipticEpsteinPrimitive

#print axioms EllipticEpsteinPrimitive.primitiveEnergy
#print axioms EllipticEpsteinPrimitive.rootToWeighted
