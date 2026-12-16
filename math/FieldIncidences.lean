module

public import ProjectiveRoots
public import ScalarPopulations
public import OriginalFieldLaw

@[expose] public section

/-! Astra 6.2. Numerical parent and child incidences at the same binary
form. A parent residue is summed out once and each marked child imposes
one root condition on the coefficients of this very form. -/
noncomputable section
namespace FieldIncidences
open Finset FiniteExpectation
open scoped BigOperators Classical

abbrev Point := ℕ×ℕ
abbrev Form (d : ℕ) := Fin (d+1)→ℤ

def evaluation (F : Form d) (P : Point) : ℤ := ProjectiveRoots.homogeneous F P.1 P.2
def norm (F : Form d) (P : Point) := (evaluation F P).natAbs
def slope (p : ℕ) (P : Point) : ℕ := ((P.1:ZMod p)*(P.2:ZMod p)⁻¹).val
def isRoot (F : Form d) (q s : ℕ) :=
  (∑i : Fin (d+1),(F i:ZMod q)*(s:ZMod q)^(i:ℕ))=0

theorem rootAtSlope (F : Form d) {q : ℕ} [Fact q.Prime] (P : Point) (unit : P.2.Coprime q) :
    q∣norm F P ↔ isRoot F q (slope q P) := by
  have nonzero : (P.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime P.2 q).mpr unit).ne_zero
  have cast : (evaluation F P:ZMod q)=ProjectiveRoots.homogeneous (fun i => (F i:ZMod q)) (P.1:ZMod q) (P.2:ZMod q) := by
    simp only [evaluation,ProjectiveRoots.homogeneous,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [norm,←Int.natCast_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd,cast,
    ProjectiveRoots.finiteValue _ _ _ nonzero,mul_eq_zero]
  simp only [pow_ne_zero _ nonzero,false_or,isRoot,slope,ZMod.natCast_zmod_val,div_eq_mul_inv]

def parents (F : Form d) (S : Finset Point) (y l : ℕ) : Finset Point :=
  S.filter (fun z => z.2.Coprime l ∧ l∣norm F z ∧ SmoothIntervals.smooth y (norm F z/l))
def candidates (F : Form d) (S : Finset Point) (y l t : ℕ) :=
  (parents F S y l).filter (fun z => slope l z=t)
def atChild (F : Form d) (l q s : ℕ) (z : Point) : Prop :=
  z.2.Coprime q ∧ slope q z=s ∧ q∣norm F z/l

def X (F : Form d) (S : Finset Point) (y l t q s : ℕ) :=
  ((candidates F S y l t).filter (atChild F l q s)).card

def incoming (F : Form d) (S : Finset Point) (q s : ℕ) : Finset Point :=
  S.filter (fun z => z.2.Coprime q ∧ slope q z=s ∧ q∣norm F z)

theorem childRoot (F : Form d) (S : Finset Point) {q : ℕ} [Fact q.Prime] (s : ℕ)
    {z : Point} (hz : z∈incoming F S q s) : isRoot F q s := by
  obtain ⟨_,u,eq,d⟩ := mem_filter.mp hz
  exact eq ▸ (rootAtSlope F z u).mp d

theorem parentChild {n l q y : ℕ} (ld : l∣n) (qd : q∣n/l) (sm : SmoothIntervals.smooth y (n/l)) :
    q∣n ∧ ScalarPopulations.hit y l (n/q) := by
  have joint := Nat.mul_dvd_of_dvd_div ld qd
  have rev : q*l∣n := Nat.mul_comm l q ▸ joint
  have dd : l∣n/q := Nat.dvd_div_of_mul_dvd rev
  have divisor : n/l/q∣n/l := Nat.div_dvd_of_dvd qd
  have eq : n/q/l=n/l/q := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm q l]
  exact ⟨(dvd_mul_right q l).trans rev,dd,eq ▸ Nat.mem_smoothNumbers_of_dvd sm divisor⟩

theorem removeParentSlope (F : Form d) (S : Finset Point) (y l q s : ℕ) (lp : 0<l) :
    (∑t∈range l,(X F S y l t q s:ℝ))=
    ∑z∈parents F S y l,if atChild F l q s z then (1:ℝ) else 0 := by
  letI : NeZero l := ⟨lp.ne'⟩
  let R := parents F S y l
  let f := fun z => if atChild F l q s z then (1:ℝ) else 0
  have eq (t) : (X F S y l t q s:ℝ)=∑z∈R.filter (fun z => slope l z=t),f z := by
    dsimp only [X,candidates,R,f];rw [←sum_filter];simp only [sum_const,nsmul_eq_mul,mul_one]
  simp_rw [eq]
  exact sum_fiberwise_of_maps_to (fun z _ => mem_range.mpr (ZMod.val_lt _)) f

/-- After the parent slope is summed out, every surviving incidence is
one of the terms of the weighted semismooth test on the child query. -/
theorem incomingBand (F : Form d) (S : Finset Point) (J : Finset ℕ) (y q s : ℕ)
    (a : ℕ→ℝ) (lp : ∀l∈J,0<l) (pos : ∀l∈J,0≤a l) :
    (∑l∈J,∑t∈range l,a l*(X F S y l t q s:ℝ)) ≤
      ∑z∈incoming F S q s,ScalarPopulations.marked y J a (norm F z/q) := by
  let inc := incoming F S q s
  let atom (l : ℕ) (z : Point) : ℝ := if ScalarPopulations.hit y l (norm F z/q) then a l else 0
  have one (l) (hl : l∈J) :
      (∑t∈range l,a l*(X F S y l t q s:ℝ))≤∑z∈inc,atom l z := by
    rw [←mul_sum,removeParentSlope _ _ _ _ _ _ (lp l hl),mul_sum]
    dsimp only [parents,inc,incoming]
    rw [sum_filter,sum_filter]
    apply sum_le_sum;intro z _
    by_cases parent : z.2.Coprime l ∧ l∣norm F z ∧ SmoothIntervals.smooth y (norm F z/l)
    · rw [if_pos parent]
      by_cases child : atChild F l q s z
      · have ok := parentChild parent.2.1 child.2.2 parent.2.2
        have incomingPoint : z.2.Coprime q ∧ slope q z=s ∧ q∣norm F z := ⟨child.1,child.2.1,ok.1⟩
        rw [if_pos child,if_pos incomingPoint,mul_one]
        simp only [atom,ok.2,if_true,le_refl]
      · rw [if_neg child,mul_zero]
        split
        · dsimp only [atom];split <;> simp [pos l hl]
        · exact le_rfl
    · rw [if_neg parent]
      split
      · dsimp only [atom];split <;> simp [pos l hl]
      · exact le_rfl
  apply (sum_le_sum one).trans_eq
  rw [sum_comm];rfl

theorem exactWeight (l : ℕ) (T c : ℝ) (lp : 0<l) :
    1/((l:ℝ)*(T*c/l))=1/(T*c) := by
  rw [show (l:ℝ)*(T*c/l)=T*c by field_simp [show (l:ℝ)≠0 by exact_mod_cast lp.ne']]

theorem weightedIncoming (F : Form d) (S : Finset Point) (J : Finset ℕ) (y q s : ℕ)
    (T : ℝ) (c : ℕ→ℝ) (tz : 0≤T) (cz : ∀l∈J,0≤c l) (lp : ∀l∈J,0<l) :
    (∑l∈J,∑t∈range l,(1/((l:ℝ)*(T*c l/l)))*(X F S y l t q s:ℝ)) ≤
    ∑z∈incoming F S q s,ScalarPopulations.marked y J (fun l => 1/(T*c l)) (norm F z/q) := by
  apply le_trans _ (incomingBand F S J y q s _ lp (fun l hl => one_div_nonneg.mpr (mul_nonneg tz (cz l hl))))
  apply sum_le_sum;intro l hl;rw [exactWeight l T (c l) (lp l hl)]

end FieldIncidences
#print axioms FieldIncidences.rootAtSlope
#print axioms FieldIncidences.childRoot
#print axioms FieldIncidences.weightedIncoming
