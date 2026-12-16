module

public import BitYPublicData
public import BitYFraction
public import BitYPublicOutcome
public import BitPrivateInitializedSlot

@[expose] public section

/-! Compile the k-only rational table to nonnegative integer coefficients.
The rest of the computation is on k and the ordinary binary input. -/
namespace BitYPublic
open BitXCode BitYCost BitYFeasible
open BitYSeed (Bounded)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree auxiliaryHeight)
open BitAuxiliaryNumberSchedule (Schedule Frame Row)
open BitYProbeCount (frame lambdas)
open BitYPre (indexed)
open BitXCode (index)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
namespace Plan
open BitAuxiliaryNumberSchedule (base du charge first sourceChild rows mount)
abbrev Coeff := ℕ × ℕ × ℕ
abbrev Line := Coeff × Coeff × Coeff
abbrev Plan := Coeff × Coeff × Coeff × Line × List Line

def main (q : ℚ) : Coeff := ((max q 0).num.toNat,0,(max q 0).den)
def aux (q : ℚ) : Coeff := (0,(max q 0).num.toNat,(max q 0).den)
def lo (k : ℕ) := main (base k / (83/100))
def line (k : ℕ) (r : Row) : Line :=
  (aux (r.width / du k), if r.source then main (r.parent / (83/100)) else aux (r.parent / du k),
   if r.child = base k then lo k else aux (r.child / du k))

def prepare (k : ℕ) : Plan :=
  (main ((BitPrivateNumberSchedule.baseRat k + BitPrivateNumberSchedule.reserve k/4
    +1077/1375)/(83/100)),lo k,aux (charge k / du k),line k (first k),
    (rows k ((k+1)^2-1) (sourceChild k)).map (line k))

def value (k N : ℕ) (t : Coeff) :=
  2 ^ (((t.1*mainDegree N+t.2.1*auxiliaryDegree k N)*N.size.size+t.2.2-1)/t.2.2)

def frameAt (k N : ℕ) (t : Line) : Frame :=
  ⟨value k N t.1,value k N t.2.1,value k N t.2.2⟩

def build (k N : ℕ) (p : Plan) : Schedule :=
  ⟨auxiliaryHeight k N,value k N p.2.1,value k N p.2.2.1,frameAt k N p.2.2.2.1,
    p.2.2.2.2.map (frameAt k N)⟩

theorem coeff (x δ : ℚ) (n : ℕ) :
    let q := max (x/δ) 0
    (q.num.toNat*n+q.den-1)/q.den = ⌈x*(n:ℚ)/δ⌉₊ := by
  intro q
  rw [BitYParameters.rounded _ _ q.den_pos]
  have d : (0:ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have h : (q.num:ℚ) = q*q.den := (div_eq_iff d.ne').mp (Rat.num_div_den q)
  have p : (0:ℚ) ≤ q.num := h.symm ▸ mul_nonneg (le_max_right _ _) d.le
  have nn : 0 ≤ q.num := by exact_mod_cast p
  rw [Nat.cast_mul,←Int.cast_natCast,Int.toNat_of_nonneg nn,mul_comm _ (n:ℚ),
    mul_div_assoc,Rat.num_div_den,show x*(n:ℚ)/δ=(n:ℚ)*(x/δ) by ring]
  by_cases pos : 0≤x/δ
  · rw [show q=x/δ from max_eq_left pos]
  · rw [show q=0 from max_eq_right (le_of_not_ge pos),mul_zero,Nat.ceil_zero,eq_comm,
      Nat.ceil_eq_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge pos)

theorem main_value (k N : ℕ) (x δ : ℚ) :
    value k N (main (x/δ)) = BitAuxiliaryNumberSchedule.alphabet N (mainDegree N) δ x := by
  simp only [value,main,zero_mul,add_zero,mul_assoc,BitAuxiliaryNumberSchedule.alphabet]
  rw [coeff]

theorem aux_value (k N : ℕ) (x δ : ℚ) :
    value k N (aux (x/δ)) = BitAuxiliaryNumberSchedule.alphabet N (auxiliaryDegree k N) δ x := by
  simp only [value,aux,zero_mul,zero_add,mul_assoc,BitAuxiliaryNumberSchedule.alphabet]
  rw [coeff]

theorem line_ok (k N : ℕ) (r : Row) :
    frameAt k N (line k r) = BitAuxiliaryNumberSchedule.frame k N r := by
  unfold frameAt line BitAuxiliaryNumberSchedule.frame
  simp only [apply_ite (value k N),lo,main_value,aux_value]
  rfl

theorem build_ok (k N : ℕ) : build k N (prepare k) = mount k N := by
  simp only [build,prepare,lo,main_value,aux_value,line_ok,List.map_map,
    Function.comp_def,mount]
  rfl

theorem raw_ok (k N : ℕ) : value k N (prepare k).1 = BitPrivateInitializedSlot.raw k N := by
  simp only [prepare,main_value]
  rfl

end Plan
end BitYPublic
#print axioms BitYPublic.Plan.build_ok
