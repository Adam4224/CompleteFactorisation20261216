module

public import BitTapeOrderCoeff

@[expose] public section

/-! The paired digit scan maintains one carry and two borrows. All
three candidates have the same padded width before the high carry. -/
namespace BitTape.Order.Add
open BitXHeap (value subDigit subDigit_eq)
open BitTape.Rect (addDigit addDigit_value)

structure Carry where
  add : Bool
  xy : Bool
  yx : Bool
  deriving Fintype, DecidableEq

def initial : Carry := ⟨false,false,false⟩

def advance (a b : Bool) (c : Carry) : Carry :=
  ⟨(addDigit a b c.add).2,(subDigit a b c.xy).2,(subDigit b a c.yx).2⟩

structure Raw where
  add : List Bool
  xy : List Bool
  yx : List Bool
  last : Carry

def raw : ℕ → List Bool → List Bool → Carry → Raw
  | 0,_,_,c => ⟨[],[],[],c⟩
  | n+1,x,y,c =>
    let a := x.headD false
    let b := y.headD false
    let r := raw n x.tail y.tail (advance a b c)
    ⟨(addDigit a b c.add).1 :: r.add,(subDigit a b c.xy).1 :: r.xy,
      (subDigit b a c.yx).1 :: r.yx,r.last⟩

theorem raw_width (n : ℕ) (x y : List Bool) (c : Carry) :
    let r := raw n x y c
    r.add.length=n ∧ r.xy.length=n ∧ r.yx.length=n := by
  induction n generalizing x y c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih x.tail y.tail (advance (x.headD false) (y.headD false) c)
    change _ ∧ _ ∧ _ at h
    simp only [raw,List.length_cons]
    rw [h.1,h.2.1,h.2.2]
    exact ⟨rfl,rfl,rfl⟩

theorem raw_values {n : ℕ} (x y : List Bool) (c : Carry) (wx : x.length≤n) (wy : y.length≤n) :
    let r := raw n x y c
    value x+value y+c.add.toNat = value r.add+2^n*r.last.add.toNat ∧
      value x+2^n*r.last.xy.toNat = value y+c.xy.toNat+value r.xy ∧
      value y+2^n*r.last.yx.toNat = value x+c.yx.toNat+value r.yx := by
  induction n generalizing x y c with
  | zero =>
    have x0 : x=[] := List.length_eq_zero_iff.mp (by omega)
    have y0 : y=[] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    simp [raw,value]
  | succ n ih =>
    let a := x.headD false
    let b := y.headD false
    let r := raw n x.tail y.tail (advance a b c)
    obtain ⟨hs,hx,hy⟩ := ih x.tail y.tail (advance a b c)
      (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega)
    have da := addDigit_value a b c.add
    have dx := subDigit_eq a b c.xy
    have dy := subDigit_eq b a c.yx
    have ex : value x=2*value x.tail+a.toNat := Rect.split_value x
    have ey : value y=2*value y.tail+b.toNat := Rect.split_value y
    change value x+value y+c.add.toNat =
        2*value r.add+(addDigit a b c.add).1.toNat+2^(n+1)*r.last.add.toNat ∧
      value x+2^(n+1)*r.last.xy.toNat=value y+c.xy.toNat+(2*value r.xy+(subDigit a b c.xy).1.toNat) ∧
      value y+2^(n+1)*r.last.yx.toNat=value x+c.yx.toNat+(2*value r.yx+(subDigit b a c.yx).1.toNat)
    change value x.tail+value y.tail+(addDigit a b c.add).2.toNat =
      value r.add+2^n*r.last.add.toNat at hs
    change value x.tail+2^n*r.last.xy.toNat = value y.tail+(subDigit a b c.xy).2.toNat+value r.xy at hx
    change value y.tail+2^n*r.last.yx.toNat = value x.tail+(subDigit b a c.yx).2.toNat+value r.yx at hy
    rw [ex,ey,pow_succ]
    constructor
    · linear_combination da.symm + 2*hs
    constructor
    · linear_combination dx + 2*hx
    · linear_combination dy + 2*hy

inductive Choice where
  | add | xy | yx
  deriving DecidableEq

instance : Fintype Choice where
  elems := {.add,.xy,.yx}
  complete i := by cases i <;> simp

def choice (a b : Bool) (c : Carry) : Choice :=
  if a=b then .add else if c.xy then .yx else .xy

def chooseSign (a b : Bool) (c : Carry) : Bool :=
  if a=b then a else if c.xy then b else a

def pick (r : Raw) : Choice → List Bool
  | .add => r.add ++ [r.last.add]
  | .xy => r.xy
  | .yx => r.yx

def ofMag (negative : Bool) (a : ℕ) : ℤ := if negative then -(a:ℤ) else a

theorem mag_signed (z : ℤ) : ofMag (Rect.Signed.sign z) z.natAbs=z := by
  cases z with
  | ofNat n => simp [ofMag,Rect.Signed.sign]
  | negSucc n =>
    have h : Int.negSucc n < 0 := by omega
    rw [ofMag,Rect.Signed.sign,decide_eq_true h]
    rfl

@[simp] theorem abs_mag (s : Bool) (v : ℕ) : (ofMag s v).natAbs=v := by
  cases s <;> simp [ofMag]

theorem sign_mag (s : Bool) (v : ℕ) :
    Rect.Signed.sign (ofMag s v) = if v=0 then false else s := by
  cases s <;> by_cases h : v=0 <;> simp_all [ofMag,Rect.Signed.sign] <;> omega

theorem selected_value {n : ℕ} (x y : List Bool) (fitx : x.length≤n) (fity : y.length≤n) (a b : Bool) :
    let r := raw n x y initial
    ofMag (chooseSign a b r.last) (value (pick r (choice a b r.last))) =
      ofMag a (value x)+ofMag b (value y) := by
  let r := raw n x y initial
  have width := raw_width n x y initial
  change r.add.length=n ∧ r.xy.length=n ∧ r.yx.length=n at width
  have h := raw_values x y initial fitx fity
  change value x+value y+false.toNat=value r.add+2^n*r.last.add.toNat ∧
      value x+2^n*r.last.xy.toNat=value y+false.toNat+value r.xy ∧
      value y+2^n*r.last.yx.toNat=value x+false.toNat+value r.yx at h
  have sum : value (pick r .add)=value x+value y := by
    rw [pick,BitXHeap.value_append,width.1]
    simp [value] at h ⊢
    exact h.1.symm
  have bound := BitXHeap.value_bound r.xy
  rw [width.2.1] at bound
  have bound' := BitXHeap.value_bound r.yx
  rw [width.2.2] at bound'
  have opp : r.last.xy=true → r.last.yx=false := by
    intro hx
    cases hy : r.last.yx
    · rfl
    · have ex := h.2.1
      have ey := h.2.2
      have p : 0<2^n := Nat.pow_pos (by decide)
      change value x+2^n*r.last.xy.toNat=value y+false.toNat+value r.xy at ex
      change value y+2^n*r.last.yx.toNat=value x+false.toNat+value r.yx at ey
      rw [hx] at ex
      rw [hy] at ey
      simp only [Bool.toNat_true,Bool.toNat_false,Nat.mul_one,Nat.add_zero] at ex ey
      omega
  change ofMag (chooseSign a b r.last) (value (pick r (choice a b r.last))) = _
  cases a <;> cases b
  · simp [choice,chooseSign,sum,ofMag]
  · cases eq : r.last.xy
    · have rel := h.2.1
      simp [eq] at rel
      simp [choice,chooseSign,eq,pick,ofMag]
      omega
    · have rel := h.2.2
      simp [opp eq] at rel
      simp [choice,chooseSign,eq,pick,ofMag]
      omega
  · cases eq : r.last.xy
    · have rel := h.2.1
      simp [eq] at rel
      simp [choice,chooseSign,eq,pick,ofMag]
      omega
    · have rel := h.2.2
      simp [opp eq] at rel
      simp [choice,chooseSign,eq,pick,ofMag]
      omega
  · simp [choice,chooseSign,sum,ofMag] <;> ring

end BitTape.Order.Add
