module

public import BitTapeOrderHeightCore

@[expose] public section

/-! Prepare both magnitude sums, the derivative, the degree and the
exact lift fuel. The product need not have more than the degree many
coefficients. All non-result temporaries are cleaned at the boundary. -/
namespace BitTape.Order.Height
open LiteralPublicOrder (Word)
open BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term bank Port)
open BitTape.Order.Lift (Slot Mem put tick lit literal store call cp cp_run mv mv_run erase tick_run fuel)
open BitArchiveProductCost (mass)
open BitYReconstruct.Height (value Room room exact_height)
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def pack (l p : Word) := put (Derivative.source l) 9 (word p)

def diffLink : Link Slot Slot where
  toSlot i := if i.val < 6 then some i else none
  fromSlot i := if i.val < 6 then some i else none
  forward := by intro i j h; split at h <;> cases h; simp_all
  backward := by intro i j h; split at h <;> cases h; simp_all

def retainMass (i : Slot) := decide (i.val=0 ∨ i.val=3)

def massLink : Link Slot Port where
  toSlot i := match i.val with
    | 0 => some .x
    | 3 => some .out
    | _ => none
  fromSlot
    | .x => some 0
    | .out => some 3
    | .y => none
  forward := by intro i j h; fin_cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def massBlock := massLink.subcall (Derivative.scan.seq (Sweep.program retainMass))

theorem mass_exec (p : Word) (H : ℕ) (hp : (mass p).size≤H) (len : p.length.size≤H) :
    massBlock.Exec (bank (word p) [] []) (bank (word p) [] (nat (mass p)))
      (400*(p.length+1)*square H+2) := by
  have r := Derivative.scan_exec p H H hp len
  have blank : ∀ i, retainMass i=false → (Derivative.source p i).length ≤ 0 := by
    intro i e; fin_cases i <;> first | exact absurd e (by decide) | exact le_rfl
  have scan := r.sweep retainMass blank rfl
  apply Block.Exec.mono (massLink.subrun scan (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl))
  unfold Derivative.unit square
  exact le_of_eq (by ring)

def prepare := ((diffLink.subcall Derivative.block).seq (call massBlock 9 31 6)).seq calculate

def budget (l p : Word) := (LiteralPublicSquare.bound l p+1).natAbs.size

theorem prepare_exec (l p : Word) (pos : 0<l.length) (hp : p.length≤l.length) :
    prepare.Exec (pack l p) (state l p (budget l p).size)
      (2500*(l.length+1)*square (budget l p)) := by
  let H := (value l.length (mass l) (mass p)).size
  let m := put (Derivative.output l) 9 (word p)
  have hb : budget l p = H := by unfold budget H; rw [exact_height]
  have r := room pos (mass l) (mass p)
  have h₁ := diffLink.subrun (m:=pack l p) (s:=m)
    (Derivative.exec l H H r.low r.len)
    (by intro i; fin_cases i <;> rfl) (by intro i;fin_cases i <;> rfl)
    (by intro i e;fin_cases i <;> first | rfl | cases e)
  have h₂ := store (mass_exec p H r.seed ((Nat.size_le_size hp).trans r.len)) 9 31 6 m
  have h₃ := calculate_exec l p pos
  rw [hb]
  apply ((h₁.seq h₂).seq h₃).mono
  change 450*(l.length+1)*Derivative.unit H H+1+(400*(p.length+1)*square H+2)+
    1+1600*(l.length+1)*square H ≤ 2500*(l.length+1)*square H
  have e : Derivative.unit H H=square H := (sq _).symm
  rw [e,mul_assoc 450,mul_assoc 400,mul_assoc 1600,mul_assoc 2500]
  have x := Nat.mul_le_mul_right (square H) (Nat.add_le_add_right hp 1)
  have y : square H ≤ (l.length+1)*square H := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have w := wide H
  omega

end BitTape.Order.Height
#print axioms BitTape.Order.Height.prepare_exec
