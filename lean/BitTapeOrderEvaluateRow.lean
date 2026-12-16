module

public import BitTapeOrderMac
public import BitTapeOrderRecover
public import BitPublicModularClock

@[expose] public section

/-! Horner evaluation in the residue ring. Both factors of a multiplication
are small residues, but the addend may be a full coefficient. -/
namespace BitTape.Order.Evaluate
open LiteralPublicOrder (Word)
open BitPublicOrderClock BitPublicLiftClock BitPublicModularClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term)
open BitTape.Order.Lift (Slot Mem put call store tick lit literal cp cp_run mv mv_run erase)
open BitTape.Order.Height (nat)
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {N : ℕ} [NeZero N]

def enc (m : ZMod N) := nat m.val

theorem len (m : ZMod N) : (enc m).length ≤ N.size+1 := by
  rw [enc,Height.len]
  exact Nat.add_le_add_right (Nat.size_le_size (ZMod.val_lt m).le) _

def sum (m z : ZMod N) (x : ℤ) := (m.val:ℤ)*(z.val:ℤ)+x

theorem residue (m z : ZMod N) (x : ℤ) : sum m z x%(N:ℤ) = (((x:ZMod N)+m*z).val:ℤ) := by
  rw [←ZMod.val_intCast]
  simp only [sum,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [add_comm]

theorem size_sum (m z : ZMod N) (x : ℤ) : (sum m z x).natAbs.size ≤ 2*N.size+x.natAbs.size+1 := by
  let y := (m.val:ℤ)*(z.val:ℤ)
  have le := Mac.product_width (m.val:ℤ) (z.val:ℤ)
  rw [Int.natAbs_natCast,Int.natAbs_natCast] at le
  have a := Nat.size_le_size (ZMod.val_lt m).le
  have b := Nat.size_le_size (ZMod.val_lt z).le
  have ly : y.natAbs.size ≤ 2*N.size+x.natAbs.size := by unfold y; omega
  have lx : x.natAbs.size ≤ 2*N.size+x.natAbs.size := by omega
  have bound₁ := (Nat.lt_size_self y.natAbs).trans_le (Nat.pow_le_pow_right (by decide) ly)
  have bound₂ := (Nat.lt_size_self x.natAbs).trans_le (Nat.pow_le_pow_right (by decide) lx)
  apply Nat.size_le.mpr
  rw [pow_succ]
  exact (Int.natAbs_add_le y x).trans_lt (by omega)

theorem rem_cost (A : ℕ) (m z : ZMod N) (x : ℤ) :
    Rem.price (sum m z x).natAbs.size N.size ≤ 36*divideTicks A x (N:ℤ) := by
  have s := size_sum m z x
  have h := Euclid.clock_bound A (sum m z x) (N:ℤ)
  rw [Int.natAbs_natCast] at h
  apply h.trans
  have e : width (sum m z x)+width (N:ℤ)+1 ≤ 3*(width x+width (N:ℤ)+1) := by
    unfold width;rw [Int.natAbs_natCast]; omega
  have r := Nat.pow_le_pow_left e 2
  unfold divideTicks
  calc
    _ ≤ 4*(16*(A+1)*(3*(width x+width (N:ℤ)+1))^2) := by gcongr
    _ = _ := by ring

theorem per (A : ℕ) (x : ℤ) :
    16*(x.natAbs.size+N.size+3)^2 ≤ divideTicks A x (N:ℤ) := by
  unfold divideTicks width
  rw [Int.natAbs_natCast,show x.natAbs.size+1+(N.size+1)+1=x.natAbs.size+N.size+3 by omega]
  exact Nat.mul_le_mul_right _ (by omega)

theorem mac_cost (A : ℕ) (m z : ZMod N) (x : ℤ) :
    Mac.price m.val.size z.val.size x.natAbs.size ≤ 4*divideTicks A x (N:ℤ) := by
  have h := Mac.price_le m.val.size z.val.size x.natAbs.size
  have a := Nat.size_le_size (ZMod.val_lt m).le
  have b := Nat.size_le_size (ZMod.val_lt z).le
  have p := per (N:=N) A x
  have g : 46*(m.val.size+1)*(z.val.size+1) ≤ 46*(N.size+1)*(N.size+1) := by gcongr
  ring_nf at g p h
  omega

theorem basic (A : ℕ) (x : ℤ) : width x+N.size+3 ≤ divideTicks A x (N:ℤ) := by
  have h := per (N:=N) A x
  unfold width
  ring_nf at h
  omega

def maca : Link Mac.Port Slot where
  toSlot
    | .x => some 1
    | .y => some 3
    | .z => some 5
    | .out => some 6
  fromSlot i := match i.val with
    | 1 => some .x
    | 3 => some .y
    | 5 => some .z
    | 6 => some .out
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro i j h;fin_cases i <;> cases h <;> rfl

def start (m : ZMod N) (p : Word) : Mem :=
  put (put (put (fun _ => []) 0 (nat N)) 1 (enc m)) 2 (word p)

def state (m : ZMod N) (p r : Word) (z : ZMod N) :=
  put (put (start m p) 3 (enc z)) 4 (word r).reverse

def keep (i : Slot) := decide (i.val ≤ 2 ∨ i.val=4 ∨ i.val=7)
def row :=
  ((((call (Stream.Shift.action .grab) 4 5 31).seq (maca.subcall Mac.block)).seq
    (call Rem.block 6 0 7)).seq (Sweep.program keep)).seq (mv 7 3)

theorem row_exec (A : ℕ) (m z : ZMod N) (p r : Word) (x : ℤ) :
    row.Exec (state m p (r++[x]) z) (state m p r ((x:ZMod N)+m*z))
      (180*divideTicks A x (N:ℤ)) := by
  let v := (x:ZMod N)+m*z
  let s1 := put (state m p r z) 5 (term x)
  let s2 := put s1 6 (term (sum m z x))
  let s3 := put s2 7 (enc v)
  let s4 := put (put (start m p) 4 (word r).reverse) 7 (enc v)
  have g := Stream.Shift.grab_exec x r
  rw [show (record x).reverse++(word r).reverse=(word (r++[x])).reverse by simp] at g
  have a := Lift.call_run g 4 5 31 (state m p (r++[x]) z) s1 (by decide)
    rfl rfl rfl rfl rfl rfl (by intro i e h _;simp [s1,state,put,e,h])
  have b := maca.subrun (m:=s1) (s:=s2) (Mac.exec (m.val:ℤ) (z.val:ℤ) x)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i e;fin_cases i <;> first | rfl | cases e)
  have pos : 0<(N:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have c := Rem.exec (a:=sum m z x) pos
  rw [residue,Int.natAbs_natCast] at c
  have step := (a.seq b).seq (store c 6 0 7 s2)
  have spill : ∀ i,keep i=false → (state m p (r++[x]) z i).length≤N.size+1 := by
    intro i h; fin_cases i <;> first | exact absurd h (by decide) | exact Nat.zero_le _ | exact len z
  have eq : Sweep.retain keep s3 = s4 := by funext i;fin_cases i <;> rfl
  have d := step.sweep keep spill eq
  have e := mv_run 7 3 s4 (enc v)
  have finish : put (put s4 7 []) 3 (enc v) = state m p r v := by funext i;fin_cases i <;> rfl
  rw [finish] at e
  apply (d.seq e).mono
  simp only [Int.natAbs_natCast]
  have := mac_cost A m z x
  have := rem_cost A m z x
  have := basic (N:=N) A x
  have := len v
  omega

end BitTape.Order.Evaluate
#print axioms BitTape.Order.Evaluate.row_exec
