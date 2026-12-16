module

public import Batteries.Tactic.OpenPrivate
public import BitPublicBranchPrice
import all BitPublicOrderClock

@[expose] public section

/-! Astra 6.2. Full public root work bounded by a quadratic polynomial
in the coefficient-word width, one logarithmic precision factor, and
the literal three binary seed counters. -/
namespace BitPublicRootPrice

open LiteralPublicOrder
open BitArchiveProductCost (mass)
open BitPublicOrderClock (multiplyTicks multiplyRun multiply_bound multiply_value)
open BitPublicLiftClock BitPublicLiftPrice BitPublicSeedPrice BitPublicBranchPrice
open LiteralPublicSquare (derivativeWord rounds targetWord)
open private size_mul mass_member from BitPublicOrderClock

set_option maxHeartbeats 12500000
set_option maxRecDepth 26000

private theorem sum_bits (a b : ℕ) : (a+b).size≤a.size+b.size+1 :=
  (BitPublicLiftBounds.size_add a b).trans (Nat.add_le_add_right (max_le (Nat.le_add_right _ _)
    (Nat.le_add_left _ _)) 1)

private theorem mass_eq (p : Word) : LiteralPublicSquare.mass p=(mass p:ℤ) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [LiteralPublicSquare.mass,List.map_cons,List.sum_cons,mass,Nat.cast_add,Int.natCast_natAbs]
    exact congrArg (fun x=>|a|+x) ih

def height (low p : Word) : ℕ :=
  let d := low.length
  let r := 1+mass low
  d*(1+mass p*r^d)*(1+r)^d

theorem height_value (low p : Word) :
    (LiteralPublicSquare.bound low p+1).natAbs=height low p+1 := by
  have exactCast : LiteralPublicSquare.bound low p+1=(height low p+1:ℕ) := by
    simp only [LiteralPublicSquare.bound,mass_eq,height,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow]
  rw [exactCast,Int.natAbs_natCast]

def heightWidth (low p : Word) : ℕ :=
  low.length.size+(mass p).size+
    low.length*((1+mass low).size+(1+(1+mass low)).size)+6

theorem height_bits (low p : Word) : (LiteralPublicSquare.bound low p+1).natAbs.size≤heightWidth low p := by
  rw [height_value]
  let d := low.length
  let r := 1+mass low
  let u := (mass p).size
  have top : ((1+r)^d).size≤d*(1+r).size+1 := BitPublicLiftBounds.size_power (1+r) d
  have lower : (r^d).size≤d*r.size+1 := BitPublicLiftBounds.size_power r d
  have left : (mass p*r^d).size≤u+d*r.size+1 := (size_mul _ _).trans (by omega)
  have bump : (1+mass p*r^d).size≤u+d*r.size+3 := (sum_bits _ _).trans (by
    change 1+(mass p*r^d).size+1≤_; omega)
  have prod := size_mul (d*(1+mass p*r^d)) ((1+r)^d)
  have first := size_mul d (1+mass p*r^d)
  have extra := sum_bits (height low p) 1
  change (height low p+1).size≤d.size+u+d*(r.size+(1+r).size)+6
  change (height low p+1).size≤(d*(1+mass p*r^d)*(1+r)^d).size+1+1 at extra
  rw [Nat.mul_add]
  omega

private theorem one_append (low : Word) : mass (low++[1])=mass low+1 := by
  induction low with
  | nil => rfl
  | cons x low ih =>
    change x.natAbs+mass (low++[1])=x.natAbs+mass low+1
    rw [ih,Nat.add_assoc]

private theorem bounded_mass (p : Word) (t : ℕ) (h : ∀x∈p,x.natAbs≤t) :
    mass p≤p.length*t := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [mass,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (h x (List.mem_cons_self))
      (ih (fun y hy=>h y (List.mem_cons_of_mem _ hy)))).trans_eq (Nat.add_comm _ _)

def derivativeWidth (low : Word) : ℕ := 2*low.length.size+(mass low+1).size

theorem derivative_fit (low : Word) : WordBound low.length (derivativeWidth low) (derivativeWord low) := by
  let d := low.length
  let M := mass low+1
  have len : (derivativeWord low).length=d := List.length_ofFn
  have bounds : ∀x∈derivativeWord low,x.natAbs≤M*d := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    have valid : i.val+1<(low++[1]).length := by
      simp only [List.length_append,List.length_singleton]
      exact Nat.add_lt_add_right i.isLt _
    have arrives : (low++[1]).getD (i.val+1) 0∈(low++[1]) := by
      rw [List.getD_eq_getElem _ _ valid]
      exact List.getElem_mem valid
    have entry : ((low++[1]).getD (i.val+1) 0).natAbs≤M := by
      change _≤mass low+1
      rw [←one_append]
      exact mass_member _ _ arrives
    rw [Int.natAbs_mul]
    have signed : ((i.val:ℤ)+1).natAbs=i.val+1 := by
      rw [←Nat.cast_one,←Nat.cast_add,Int.natAbs_natCast]
    rw [signed]
    exact Nat.mul_le_mul entry i.isLt
  have cap : mass (derivativeWord low)≤d*(M*d) := by
    simpa only [len] using bounded_mass (derivativeWord low) (M*d) bounds
  refine ⟨len.le,(Nat.size_le_size cap).trans ?_⟩
  have a := size_mul d (M*d)
  have b := size_mul M d
  change (d*(M*d)).size≤2*d.size+M.size
  omega

def targetWidth (low p : Word) : ℕ :=
  2*derivativeWidth low+2*shiftWidth low+(mass p).size

def targetPrice (A : ℕ) (low p : Word) : ℕ :=
  let d := low.length
  let w := derivativeWidth low
  let v := (mass low).size
  multiplyTicks A d v w w (1+mass low).size+
    multiplyTicks A d v (2*w+shiftWidth low) (mass p).size (1+mass low).size+
    32*(A+1)*(d+1)^2*(v+1)*(d.size+1)

theorem target_bounds (A : ℕ) (low p : Word) (pos : 0<low.length) (pFit : p.length≤low.length) :
    WordBound low.length (targetWidth low p) (targetWord low p) ∧
      (targetRun A low p).2≤targetPrice A low p := by
  let d := derivativeWord low
  let v := derivativeWidth low
  let square := multiply low d d
  have dFit : WordBound low.length v d := derivative_fit low
  have sqFit : WordBound low.length (2*v+shiftWidth low) square :=
    (times pos dFit dFit).more (by change v+v+shiftWidth low≤2*v+shiftWidth low; omega)
  have full : WordBound low.length (targetWidth low p) (multiply low square p) := by
    refine (times pos sqFit ⟨pFit,le_rfl⟩).more ?_
    change 2*v+shiftWidth low+(mass p).size+shiftWidth low≤2*v+2*shiftWidth low+(mass p).size
    omega
  refine ⟨full,?_⟩
  simp only [targetRun,multiply_value,targetPrice]
  exact Nat.add_le_add_right
    (Nat.add_le_add
      (multiply_bound A low d d pos v v (mass low).size dFit.len dFit.len dFit.bits dFit.bits le_rfl)
      (multiply_bound A low square p pos (2*v+shiftWidth low) (mass p).size (mass low).size
        sqFit.len pFit sqFit.bits le_rfl le_rfl)) _

def seedWidth (low p : Word) : ℕ := max 2 (max low.length.size (targetWidth low p))

def liftWidth (low p : Word) : ℕ :=
  max (low.length.size+2*heightWidth low p+2) (2*seedWidth low p+shiftWidth low+2)

theorem rounds_bits (low p : Word) : rounds low p≤(heightWidth low p).size :=
  Nat.size_le_size (height_bits low p)

def recoverPrice (A : ℕ) (low p : Word) : ℕ :=
  let d := low.length
  let U := seedWidth low p
  let W := liftWidth low p
  let t := rounds low p
  targetPrice A low p+
    (2^d+1)^3*(seedPrice A low U W t+32*(A+1)*(d+1)^2)+
    128*(A+1)*(d+1)^3*(heightWidth low p+1)^2

theorem recover_bound (A : ℕ) (low p : Word) (pos : 0<low.length) (pFit : p.length≤low.length) :
    (recoverRun A low p).2≤recoverPrice A low p := by
  let d := low.length
  let U := seedWidth low p
  let W := liftWidth low p
  let t := rounds low p
  let T := targetWord low p
  let C := seedPrice A low U W t
  have dFit : d.size≤U := (le_max_left _ _).trans (le_max_right _ _)
  have two : 2≤U := le_max_left _ _
  have targetCap : targetWidth low p≤U := (le_max_right _ _).trans (le_max_right _ _)
  have bounds := target_bounds A low p pos pFit
  have cFit : WordBound d U T := bounds.1.more targetCap
  have state : BitPublicLiftBounds.stateBudget low p≤W := by
    have h := height_bits low p
    apply le_trans _ (le_max_left _ _)
    unfold BitPublicLiftBounds.stateBudget
    omega
  have const : 2*U+shiftWidth low+2≤W := le_max_right _ _
  have trials (a y b : ℕ) :
      (seedRun A low T t (PublicSquareSeedCounter.digits d a) (PublicSquareSeedCounter.digits d y)
        (PublicSquareSeedCounter.digits d b)).2≤ C :=
    seed_bound A low p T a y b U W t pos dFit two cFit state const le_rfl
  have trip := triples_bound_digits A d (seedRun A low T t) C trials
  have bookkeeping :
      128*(A+1)*(d+1)^3*((LiteralPublicSquare.bound low p+1).natAbs.size+1)^2≤
        128*(A+1)*(d+1)^3*(heightWidth low p+1)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (height_bits low p) _) _)
  simp only [recoverRun,target_value]
  exact Nat.add_le_add (Nat.add_le_add bounds.2 trip) bookkeeping

theorem recover_fit (A : ℕ) (low p w : Word) (pos : 0<low.length) (pFit : p.length≤low.length)
    (got : (recoverRun A low p).1=some w) :
    WordBound low.length (branchWidth (liftWidth low p)) w := by
  rw [recover_value] at got
  let T := targetWord low p
  let U := seedWidth low p
  let W := liftWidth low p
  let t := rounds low p
  obtain ⟨a,y,b,_,_,_,returned⟩ := PublicSquareSeedCounter.triples_returns _ _ got
  have dFit : low.length.size≤U := (le_max_left _ _).trans (le_max_right _ _)
  have targetCap : targetWidth low p≤U := (le_max_right _ _).trans (le_max_right _ _)
  have cFit : WordBound low.length U T := (target_bounds A low p pos pFit).1.more targetCap
  have state : BitPublicLiftBounds.stateBudget low p≤W := by
    have h := height_bits low p
    apply le_trans _ (le_max_left _ _)
    unfold BitPublicLiftBounds.stateBudget
    omega
  have const : 2*U+shiftWidth low+2≤W := le_max_right _ _
  have check := (branch_bounds A low p T a y b U W t pos dFit cFit state const le_rfl).1
  unfold LiteralPublicRootLift.seeds at returned
  split at returned
  · dsimp only at returned
    split at returned
    · exact (Option.some.inj returned) ▸ check
    · cases returned
  · cases returned

end BitPublicRootPrice

set_option linter.hashCommand false in
#print axioms BitPublicRootPrice.recover_bound
set_option linter.hashCommand false in
#print axioms BitPublicRootPrice.recover_fit
