module

public import PhysicalCellCover

@[expose] public section

/-! Astra 6.2. Exact integer partition obtained by rounding the successive
multiplicative cutoffs from the physical outer endpoint downwards. -/
noncomputable section
namespace PhysicalGeometricCells
open Finset Real CoefficientCellLaw
open scoped Classical BigOperators

def level (X r : ℝ) (i : ℕ) := X/(1+r)^i
def node (X r : ℝ) (i : ℕ) : ℕ := ⌊level X r i⌋₊
def block (X r : ℝ) (i : ℕ) := Ioc (node X r (i+1)) (node X r i)
def length (X r : ℝ) (i : ℕ) := node X r i-node X r (i+1)

theorem down {X r : ℝ} (xp : 0≤X) (rp : 0<r) : Antitone (level X r) := by
  intro i j ij
  exact div_le_div_of_nonneg_left xp (pow_pos (by linarith only [rp] : 0<1+r) _)
    (pow_le_pow_right₀ (by linarith only [rp] : 1≤1+r) ij)

theorem edge {X r : ℝ} (rp : 0<r) (i : ℕ) : level X r i=(1+r)*level X r (i+1) := by
  dsimp only [level]
  rw [pow_succ]
  field_simp [(by linarith only [rp] : 1+r≠0),pow_ne_zero i (by linarith only [rp] : 1+r≠0)]

theorem stop {X r B : ℝ} (bp : 0<B) (bx : B≤X) (rp : 0<r) :
    ∃j : ℕ,B≤level X r j ∧ level X r j<(1+r)*B := by
  obtain ⟨i,large⟩ := pow_unbounded_of_one_lt (X/B) (by linarith only [rp] : 1<1+r)
  have crossings : ∃k : ℕ,level X r k<B := ⟨i,(div_lt_iff₀ (pow_pos (by linarith only [rp] : 0<1+r) _)).mpr
    ((div_lt_iff₀ bp).mp large |>.trans_eq (mul_comm _ _))⟩
  have hit := Nat.find_spec crossings
  have nz : Nat.find crossings≠0 := fun eq => by
    rw [eq,level,pow_zero,div_one] at hit
    exact (not_lt_of_ge bx) hit
  obtain ⟨j,low⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have prev := Nat.find_min crossings (show j<Nat.find crossings by omega)
  rw [low] at hit
  exact ⟨j,le_of_not_gt prev,(edge rp j).le.trans_lt (mul_lt_mul_of_pos_left hit (by linarith only [rp]))⟩

theorem covers {X r : ℝ} (xp : 0≤X) (rp : 0<r) (J n : ℕ) :
    (∃i<J,n∈block X r i) ↔ node X r J<n ∧ n≤node X r 0 := by
  have anti : Antitone (node X r) := fun _ _ h => Nat.floor_mono (down xp rp h)
  induction J with
  | zero => simp
  | succ k ih =>
    constructor
    · rintro ⟨i,ik,hn⟩;obtain ⟨a,b⟩ := mem_Ioc.mp hn
      exact ⟨(anti (Nat.succ_le_succ (Nat.le_of_lt_succ ik))).trans_lt a,b.trans (anti (Nat.zero_le _))⟩
    · rintro ⟨a,b⟩;by_cases edge : n≤node X r k
      · exact ⟨k,Nat.lt_succ_self _,mem_Ioc.mpr ⟨a,edge⟩⟩
      · obtain ⟨i,ik,hin⟩ := ih.mpr ⟨lt_of_not_ge edge,b⟩
        exact ⟨i,ik.trans (Nat.lt_succ_self _),hin⟩

theorem disjoint {X r : ℝ} (xp : 0≤X) (rp : 0<r) {i j : ℕ} (ne : i≠j) : Disjoint (block X r i) (block X r j) := by
  have cut {i j n : ℕ} (lt : i<j) (a : n∈block X r i) (b : n∈block X r j) : False := by
    have lo : node X r (i+1)<n := (mem_Ioc.mp a).1
    exact (not_le_of_gt lo) ((mem_Ioc.mp b).2.trans (Nat.floor_mono (down xp rp lt)))
  exact disjoint_left.mpr (fun _ a b => (lt_or_gt_of_ne ne).elim (fun lt => cut lt a b) (fun lt => cut lt b a))

theorem width {X r : ℝ} (xp : 0≤X) (rp : 0<r) (r1 : r≤1) (i : ℕ)
    (fine : 4≤r*level X r (i+1)) :
    let x := node X r (i+1)
    let len := length X r i
    0<x ∧ 0<len ∧ r/2≤(len:ℝ)/x ∧ (len:ℝ)/x≤2*r := by
  intro x len
  let t := level X r (i+1)
  have tp : 0<t := pos_of_mul_pos_right (by change 0<r*level X r (i+1);linarith only [fine]) rp.le
  have lo : (x:ℝ)≤t := Nat.floor_le tp.le
  have hi : t<(x:ℝ)+1 := Nat.lt_floor_add_one _
  have tt := edge (X:=X) rp i
  have op : 0≤level X r i := tt ▸ mul_nonneg (by linarith only [rp]) tp.le
  have d := Nat.floor_mono (down xp rp (Nat.le_succ i))
  have leq : node X r i=x+len := (Nat.add_sub_of_le d).symm
  have top := Nat.floor_le op
  have bot := Nat.lt_floor_add_one (level X r i)
  rw [show ⌊level X r i⌋₊=node X r i from rfl,leq,Nat.cast_add,tt] at top bot
  change 4≤r*t at fine
  change (x:ℝ)+(len:ℝ)≤(1+r)*t at top
  change (1+r)*t<(x:ℝ)+(len:ℝ)+1 at bot
  have xx : 0<(x:ℝ) := by nlinarith only [hi,fine,mul_le_of_le_one_left tp.le r1]
  have alo := mul_le_mul_of_nonneg_left lo rp.le
  have ahi := mul_lt_mul_of_pos_left hi rp
  have w₁ : r/2*(x:ℝ)≤len := by nlinarith only [bot,lo,alo,fine]
  have w₂ : (len:ℝ)≤2*r*x := by nlinarith only [top,hi,ahi,fine,r1]
  exact ⟨Nat.cast_pos.mp xx,Nat.cast_pos.mp ((mul_pos (half_pos rp) xx).trans_le w₁),(le_div_iff₀ xx).mpr w₁,(div_le_iff₀ xx).mpr w₂⟩

theorem reflection {X r : ℝ} (i m : ℕ) (sgn : ℤ) (unit : sgn*sgn=1) (wide : 2*m≤length X r i)
    (v : ℤ) :
    let I : Interval m := ⟨node X r (i+1)+1,length X r i,wide,sgn,unit⟩
    PhysicalCellCover.member I v ↔ (node X r (i+1):ℤ)<sgn*v ∧ sgn*v≤(node X r i:ℤ) := by
  change (↑(node X r (i+1)+1:ℕ):ℤ)≤sgn*v ∧ sgn*v<↑(node X r (i+1)+1+length X r i:ℕ) ↔ _
  unfold length;omega

end PhysicalGeometricCells
#print axioms PhysicalGeometricCells.stop
#print axioms PhysicalGeometricCells.covers
#print axioms PhysicalGeometricCells.width
