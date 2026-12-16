module

public import Batteries.Tactic.OpenPrivate
public import BitSeedSelection
public import LateAuxiliaryRawQuota
public import LateAuxiliaryExecutedSchedule
import all BitSeedSelection

@[expose] public section

/-! Astra 6.2. Evaluate the actual auxiliary itinerary with rational
arithmetic and mount its integer selectors once. -/
namespace BitAuxiliaryNumberSchedule

open BitSeedSelection.IntegerSchedule (auxiliaryDigit baseDenominator
  auxiliaryDegree auxiliaryHeight mainDegree)

structure Row where
  parent : ℚ
  width : ℚ
  child : ℚ
  source : Bool

def base (k : ℕ) : ℚ := (auxiliaryDigit k : ℚ)/baseDenominator k
def epsilon (k : ℕ) : ℚ := 1/(2^k:ℕ)
def grid (k : ℕ) : ℚ := (epsilon k)^5
def reserve (k : ℕ) : ℚ := (epsilon k)^2
def du (k : ℕ) : ℚ := 3*base k/2
def charge (k : ℕ) : ℚ := base k+epsilon k
def lossDen (k : ℕ) : ℚ := 3*(charge k-1/(3*du k*base k)-reserve k)
def round (k : ℕ) (x : ℚ) : ℚ := (⌈x/grid k⌉₊:ℕ)*grid k

def sourceChild (k : ℕ) : ℚ :=
  round k ((1/du k+du k*(1024+charge k+reserve k)/2)/(lossDen k-du k/2))

def first (k : ℕ) : Row :=
  let c := sourceChild k
  ⟨1024,round k ((1024+c+charge k+reserve k)/2),c,true⟩

def inner (k : ℕ) (p : ℚ) : Row :=
  let w := round k ((p+charge k+reserve k)/2)
  ⟨p,w,max (base k) (round k ((1/du k+du k*w)/lossDen k)),false⟩

def rows (k : ℕ) : ℕ→ℚ→List Row
  | 0,_ => []
  | fuel+1,p =>
    if p≤base k then [] else let r := inner k p; r :: rows k fuel r.child

def table (k : ℕ) : List Row := first k :: rows k ((k+1)^2-1) (sourceChild k)

def alphabet (N d : ℕ) (δ E : ℚ) : ℕ := 2^⌈E*((d*N.size.size:ℕ):ℚ)/δ⌉₊

def baseCut (k N : ℕ) : ℕ := alphabet N (mainDegree N) (83/100) (base k)
def inverse (k N : ℕ) : ℕ := alphabet N (auxiliaryDegree k N) (du k) (charge k)

structure Frame where
  width : ℕ
  parent : ℕ
  child : ℕ

def frame (k N : ℕ) (r : Row) : Frame :=
  let d := auxiliaryDegree k N
  ⟨alphabet N d (du k) r.width,
    if r.source then alphabet N (mainDegree N) (83/100) r.parent
      else alphabet N d (du k) r.parent,
    if r.child=base k then baseCut k N else alphabet N d (du k) r.child⟩

structure Schedule where
  height : ℕ
  base : ℕ
  inverse : ℕ
  first : Frame
  tail : List Frame

def mount (k N : ℕ) : Schedule :=
  ⟨auxiliaryHeight k N,baseCut k N,inverse k N,frame k N (first k),
    (rows k ((k+1)^2-1) (sourceChild k)).map (frame k N)⟩

noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
open private auxiliaryDigit_eq from BitSeedSelection

private theorem base_value (k : ℕ) : (base k:ℝ)=LateAuxiliarySchedule.base k := by
  rw [base,auxiliaryDigit_eq,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  rfl

private theorem ceil_cast (x : ℚ) : ⌈(x:ℝ)⌉₊=⌈x⌉₊ := by
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by exact_mod_cast (Nat.le_ceil x))
  · exact Nat.ceil_le.mpr (by exact_mod_cast (Nat.le_ceil (x:ℝ)))

private theorem epsilon_value (k : ℕ) : (epsilon k:ℝ)=LateAuxiliarySchedule.epsilon k := by
  simp only [epsilon,LateAuxiliarySchedule.epsilon,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]

private theorem du_value (k : ℕ) : (du k:ℝ)=LateAuxiliarySchedule.du k := by
  norm_num [du,LateAuxiliarySchedule.du,base_value]

private theorem charge_value (k : ℕ) : (charge k:ℝ)=LateAuxiliarySchedule.charge k := by
  rw [charge,Rat.cast_add,base_value,epsilon_value,LateAuxiliarySchedule.charge]

private theorem reserve_value (k : ℕ) : (reserve k:ℝ)=LateAuxiliarySchedule.reserve k := by
  rw [reserve,Rat.cast_pow,epsilon_value,LateAuxiliarySchedule.reserve]

private theorem grid_value (k : ℕ) : (grid k:ℝ)=LateAuxiliarySchedule.grid k := by
  rw [grid,Rat.cast_pow,epsilon_value,LateAuxiliarySchedule.grid]

private theorem loss_value (k : ℕ) : (lossDen k:ℝ)=LateAuxiliarySchedule.lossDen k := by
  norm_num [lossDen,LateAuxiliarySchedule.lossDen,LateAuxiliarySchedule.rationalLoss,
    charge_value,du_value,base_value,reserve_value]

private theorem round_value (k : ℕ) (x : ℚ) :
    (round k x:ℝ)=LateAuxiliarySchedule.round k (x:ℝ) := by
  unfold round LateAuxiliarySchedule.round
  rw [Rat.cast_mul,Rat.cast_natCast,grid_value,←ceil_cast,Rat.cast_div,grid_value]

private theorem source_value (k : ℕ) : (sourceChild k:ℝ)=LateAuxiliarySchedule.sourceChild k := by
  norm_num [sourceChild,round_value,LateAuxiliarySchedule.sourceChild,LateAuxiliarySchedule.sourceRaw,
    LateAuxiliarySchedule.sourceCut,du_value,charge_value,reserve_value,loss_value]

def model (r : Row) : LateAuxiliarySchedule.Row := ⟨r.parent,r.width,r.child,r.source⟩

private theorem first_value (k : ℕ) : model (first k)=LateAuxiliarySchedule.first k := by
  norm_num [model,first,round_value,source_value,LateAuxiliarySchedule.first,
    LateAuxiliarySchedule.sourceWidth,LateAuxiliarySchedule.sourceCut,charge_value,reserve_value]

private theorem max_value (a b : ℚ) : ((max a b:ℚ):ℝ)=max (a:ℝ) (b:ℝ) := by
  rcases le_total a b with le | le
  · rw [max_eq_right le,max_eq_right (by exact_mod_cast le : (a:ℝ)≤(b:ℝ))]
  · rw [max_eq_left le,max_eq_left (by exact_mod_cast le : (b:ℝ)≤(a:ℝ))]

private theorem inner_value (k : ℕ) (p : ℚ) :
    model (inner k p)=
      ⟨(p:ℝ),LateAuxiliarySchedule.innerWidth k p,LateAuxiliarySchedule.innerChild k p,false⟩ := by
  norm_num [model,inner,round_value,max_value,base_value,LateAuxiliarySchedule.innerWidth,
    LateAuxiliarySchedule.innerChild,du_value,charge_value,reserve_value,loss_value]

theorem rows_value (k f : ℕ) (p : ℚ) :
    (rows k f p).map model=LateAuxiliarySchedule.innerRows k f (p:ℝ) := by
  induction f generalizing p with
  | zero => rfl
  | succ f ih =>
    have child : ((inner k p).child:ℝ)=LateAuxiliarySchedule.innerChild k (p:ℝ) :=
      congrArg LateAuxiliarySchedule.Row.child (inner_value k p)
    have test : p≤base k ↔ (p:ℝ)≤LateAuxiliarySchedule.base k := by
      rw [←base_value]
      exact_mod_cast Iff.rfl
    by_cases h : p≤base k
    · simp only [rows,LateAuxiliarySchedule.innerRows,if_pos h,if_pos (test.mp h),List.map_nil]
    · simp only [rows,LateAuxiliarySchedule.innerRows,if_neg h,if_neg (fun ok=>h (test.mpr ok)),
        List.map_cons,inner_value,ih,child]

theorem table_value (k : ℕ) : (table k).map model=LateAuxiliarySchedule.table k := by
  simp only [table,LateAuxiliarySchedule.table,List.map_cons,first_value,rows_value,source_value]

private theorem alphabet_value (N d : ℕ) (δ E : ℚ) :
    alphabet N d δ E=2^⌈(E:ℝ)*(d*N.size.size:ℕ)/(δ:ℝ)⌉₊ := by
  unfold alphabet
  rw [←ceil_cast,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]

theorem baseCut_value {k N : ℕ} (pos : 0<N) : baseCut k N=LateAuxiliarySchedule.baseCut k N := by
  rw [baseCut,alphabet_value,BitSeedSelection.IntegerSchedule.mainDegree_eq pos,base_value]
  norm_num [LateAuxiliarySchedule.baseCut,LateAuxiliarySchedule.mainD,
    AuxiliaryPrintedScales.alphabet,AuxiliaryPrintedScales.bits,AuxiliaryPrintedScales.time,
    FifthWindowCase.mainDegree]

theorem inverse_value {k N : ℕ} (pos : 0<N) : inverse k N=LateAuxiliaryRawQuota.inverse k N := by
  rw [inverse,alphabet_value,BitSeedSelection.IntegerSchedule.auxiliaryDegree_eq pos,du_value,charge_value]
  rfl

def referenceFrame (k N : ℕ) (r : LateAuxiliarySchedule.Row) : Frame :=
  ⟨LateAuxiliarySchedule.widthAt k r N,LateAuxiliarySchedule.parentAt k r N,
    LateAuxiliarySchedule.childAt k r N⟩

theorem frame_value {k N : ℕ} (pos : 0<N) (r : Row) :
    frame k N r=referenceFrame k N (model r) := by
  have test : r.child=base k ↔ (r.child:ℝ)=LateAuxiliarySchedule.base k := by
    rw [←base_value]
    exact_mod_cast Iff.rfl
  have childTest : (r.child:ℝ)=LateAuxiliarySchedule.base k ↔ r.child=base k := test.symm
  cases flag : r.source <;>
    norm_num [frame,referenceFrame,LateAuxiliarySchedule.widthAt,LateAuxiliarySchedule.parentAt,
      LateAuxiliarySchedule.childAt,model,flag,childTest,baseCut_value pos,
      alphabet_value,BitSeedSelection.IntegerSchedule.auxiliaryDegree_eq pos,
      BitSeedSelection.IntegerSchedule.mainDegree_eq pos,du_value,AuxiliaryPrintedScales.alphabet,
      AuxiliaryPrintedScales.bits,AuxiliaryPrintedScales.time,LateAuxiliarySchedule.fieldDegree,
      LateAuxiliarySchedule.mainD,FifthWindowCase.mainDegree]

def reference (k N : ℕ) : Schedule :=
  ⟨LateAuxiliarySchedule.fieldHeight k N,LateAuxiliarySchedule.baseCut k N,
    LateAuxiliaryRawQuota.inverse k N,referenceFrame k N (LateAuxiliarySchedule.first k),
    (LateAuxiliaryExecutedSchedule.rest k).map (referenceFrame k N)⟩

theorem mount_value {k N : ℕ} (pos : 0<N) : mount k N=reference k N := by
  have tail : (rows k ((k+1)^2-1) (sourceChild k)).map model=LateAuxiliaryExecutedSchedule.rest k := by
    simp only [rows_value,source_value,LateAuxiliaryExecutedSchedule.rest,LateAuxiliarySchedule.table,
      List.tail_cons]
  unfold mount reference
  rw [←tail,List.map_map]
  have mapFrame : frame k N=fun r=>referenceFrame k N (model r) :=
    funext (frame_value pos)
  simp only [Function.comp_def,frame_value pos,BitSeedSelection.IntegerSchedule.auxiliaryHeight_eq pos,
    baseCut_value pos,inverse_value pos,first_value,mapFrame]

end
end BitAuxiliaryNumberSchedule

set_option linter.hashCommand false in
#print axioms BitAuxiliaryNumberSchedule.mount_value
