module

public import Batteries.Tactic.OpenPrivate
public import BitPublicLiftClock
import all BitArchiveProductCost
import all BitPublicOrderClock

@[expose] public section

/-! Astra 6.2. The modulus and the two carried coefficient words are
uniformly bounded throughout the literal public Hensel loop. -/
namespace BitPublicLiftBounds

open LiteralPublicOrder LiteralPublicRootLift
open BitArchiveProductCost (mass scale_mass add_mass multiply_mass)
open BitPublicOrderClock (width)
open private size_mul size_of_lt from BitPublicOrderClock
open private initial_mass from BitArchiveProductCost

set_option maxHeartbeats 5500000
set_option maxRecDepth 20000

theorem size_add (a b : ℕ) : (a+b).size≤max a.size b.size+1 := by
  apply size_of_lt
  rw [pow_succ',two_mul]
  have p (n : ℕ) (h : n.size≤max a.size b.size) : n<2^max a.size b.size :=
    (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) h)
  exact Nat.add_lt_add (p _ (le_max_left _ _)) (p _ (le_max_right _ _))

theorem size_power (a n : ℕ) : (a^n).size≤n*a.size+1 := by
  induction n with
  | zero => simp only [pow_zero,zero_mul,zero_add]; decide
  | succ n ih =>
    rw [pow_succ]
    exact (size_mul _ _).trans ((Nat.add_le_add_right ih _).trans_eq (by ring))

theorem addition (p q : Word) :
    (mass (add p q)).size≤max (mass p).size (mass q).size+1 :=
  (Nat.size_le_size (add_mass p q)).trans (size_add _ _)

theorem subtraction (p q : Word) :
    (mass (sub p q)).size≤max (mass p).size (mass q).size+1 := by
  have massNeg : mass (scale (-1) q)=mass q := by
    rw [scale_mass,Int.natAbs_neg,Int.natAbs_one,one_mul]
  simpa only [sub,massNeg] using addition p (scale (-1) q)

theorem scaling (a : ℤ) (p : Word) :
    (mass (scale a p)).size≤a.natAbs.size+(mass p).size := by
  rw [scale_mass]
  exact size_mul _ _

theorem product (low p q : Word) (pLen : p.length≤low.length) (qLen : q.length≤low.length) :
    (mass (multiply low p q)).size≤
      (mass p).size+(mass q).size+2*low.length*(1+mass low).size+1 := by
  apply (Nat.size_le_size (multiply_mass low p q pLen qLen)).trans
  calc
    _ ≤ ((1+mass low)^(2*low.length)).size+(mass p*mass q).size := size_mul _ _
    _ ≤ (2*low.length*(1+mass low).size+1)+((mass p).size+(mass q).size) :=
      Nat.add_le_add (size_power _ _) (size_mul _ _)
    _ = _ := by ring

theorem center_mass (q : ℤ) (pos : 0<q) (p : Word) :
    mass (coefficientMod q p)≤p.length*q.natAbs := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons x p ih =>
    have step : (HenselCertificate.center q x).natAbs≤q.natAbs := by
      have z : ((HenselCertificate.center q x).natAbs:ℤ)≤(q.natAbs:ℤ) := by
        simpa only [Int.natCast_natAbs,abs_of_nonneg pos.le] using LiteralLiftWidth.center_abs pos x
      exact_mod_cast z
    simp only [coefficientMod,List.map_cons,mass,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add step ih).trans_eq (Nat.add_comm _ _)

theorem center_width (q : ℤ) (pos : 0<q) (p : Word) :
    (mass (coefficientMod q p)).size≤p.length.size+q.natAbs.size :=
  (Nat.size_le_size (center_mass q pos p)).trans (size_mul _ _)

private theorem fourth_abs (x : ℤ) : (x/4).natAbs≤x.natAbs+1 := by
  have lo := neg_abs_le x
  have hi := le_abs_self x
  have near : |x/4|≤|x|+1 := abs_le.mpr ⟨by omega,by omega⟩
  have cast : ((x/4).natAbs:ℤ)≤((x.natAbs+1:ℕ):ℤ) := by
    simpa only [Int.natCast_natAbs,Nat.cast_add,Nat.cast_one] using near
  exact_mod_cast cast

theorem fourth_mass (p : Word) : mass (coefficientDiv 4 p)≤mass p+p.length := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    change (a/4).natAbs+mass (coefficientDiv 4 p)≤a.natAbs+mass p+(p.length+1)
    have first := fourth_abs a
    omega

theorem fourth_width (p : Word) :
    (mass (coefficientDiv 4 p)).size≤max (mass p).size p.length.size+1 :=
  (Nat.size_le_size (fourth_mass p)).trans (size_add _ _)

theorem digit_mass (d a : ℕ) : mass (PublicSquareSeedCounter.digits d a)≤d := by
  induction d generalizing a with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [PublicSquareSeedCounter.digits,mass,Int.natAbs_natCast]
    have head := Nat.mod_lt a (by decide : 0<2)
    have tail := ih (a/2)
    omega

theorem last_step (low w c : Word) (t : ℕ) (s : BitPublicLiftClock.State) :
    iterate low w c (t+1) s=liftStep low w c (iterate low w c t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    change iterate low w c (t+1) (liftStep low w c s)=
      liftStep low w c (iterate low w c t (liftStep low w c s))
    exact ih _

theorem positive_modulus (low w c y b : Word) (t : ℕ) :
    0<(iterate low w c t (2,y,b)).1 := by rw [LiteralLiftWidth.modulus]; positivity

theorem state_length (low w c : Word) (pos : 0<low.length) (t : ℕ)
    (s : BitPublicLiftClock.State)
    (hy : s.2.1.length=low.length) (hb : s.2.2.length=low.length) :
    (iterate low w c t s).2.1.length=low.length ∧ (iterate low w c t s).2.2.length=low.length := by
  induction t generalizing s with
  | zero => exact ⟨hy,hb⟩
  | succ t ih =>
    have step := lift_width low w c pos s hy
    exact ih _ step.1 step.2

theorem centered_state (low w c : Word) (pos : 0<low.length) (s : BitPublicLiftClock.State)
    (qPos : 0<s.1) (len : s.2.1.length=low.length) :
    let next := liftStep low w c s
    (mass next.2.1).size≤low.length.size+next.1.natAbs.size ∧
    (mass next.2.2).size≤low.length.size+next.1.natAbs.size := by
  rcases s with ⟨q,y,b⟩
  let u := add y (multiply low (sub (sub c (multiply low y y)) (multiply low w y)) b)
  let v := multiply low b (sub (initial low.length 2) (multiply low (add (scale 2 u) w) b))
  have ul : u.length=low.length := by simp only [u,add_length,len,multiply_length _ _ _ pos,max_self]
  have vl : v.length=low.length := multiply_length _ _ _ pos
  have qp : 0<q^2 := by change 0<q at qPos; positivity
  change (mass (coefficientMod (q^2) u)).size≤low.length.size+(q^2:ℤ).natAbs.size ∧
    (mass (coefficientMod (q^2) v)).size≤low.length.size+(q^2:ℤ).natAbs.size
  constructor
  · simpa only [ul] using center_width (q^2) qp u
  · simpa only [vl] using center_width (q^2) qp v

def stateBudget (low p : Word) : ℕ :=
  low.length.size+2*(LiteralPublicSquare.bound low p+1).natAbs.size+2

/-- Both live coefficient words are bounded in every precision round on
the actual binary candidate stream, including the initial seed. -/
theorem state_width (low p w c : Word) (a b : ℕ) (pos : 0<low.length)
    (t : ℕ) (within : t≤LiteralPublicSquare.rounds low p) :
    let y := PublicSquareSeedCounter.digits low.length a
    let z := PublicSquareSeedCounter.digits low.length b
    let state := iterate low w c t (2,y,z)
    state.1.natAbs.size≤stateBudget low p ∧
    (mass state.2.1).size≤stateBudget low p ∧
    (mass state.2.2).size≤stateBudget low p := by
  dsimp only
  let y := PublicSquareSeedCounter.digits low.length a
  let z := PublicSquareSeedCounter.digits low.length b
  have bound : (iterate low w c t (2,y,z)).1.natAbs.size≤
      2*(LiteralPublicSquare.bound low p+1).natAbs.size+2 :=
    LiteralLiftWidth.modulus_width low p w c y z within
  refine ⟨bound.trans (by unfold stateBudget; omega),?_⟩
  cases t with
  | zero =>
    have dy := Nat.size_le_size (digit_mass low.length a)
    have dz := Nat.size_le_size (digit_mass low.length b)
    change (mass y).size≤stateBudget low p ∧ (mass z).size≤stateBudget low p
    exact ⟨dy.trans (by unfold stateBudget; omega),dz.trans (by unfold stateBudget; omega)⟩
  | succ t =>
    let earlier := iterate low w c t (2,y,z)
    have len := state_length low w c pos t (2,y,z)
      (PublicSquareSeedCounter.digits_length _ _) (PublicSquareSeedCounter.digits_length _ _)
    have center := centered_state low w c pos earlier (positive_modulus low w c y z t) len.1
    change (mass (iterate low w c (t+1) (2,y,z)).2.1).size≤stateBudget low p ∧
      (mass (iterate low w c (t+1) (2,y,z)).2.2).size≤stateBudget low p
    rw [last_step]
    have qFit : (liftStep low w c earlier).1.natAbs.size≤
        2*(LiteralPublicSquare.bound low p+1).natAbs.size+2 := by
      rwa [last_step] at bound
    have final : low.length.size+(liftStep low w c earlier).1.natAbs.size≤stateBudget low p := by
      unfold stateBudget
      omega
    exact ⟨center.1.trans final,center.2.trans final⟩

end BitPublicLiftBounds

set_option linter.hashCommand false in
#print axioms BitPublicLiftBounds.state_width
